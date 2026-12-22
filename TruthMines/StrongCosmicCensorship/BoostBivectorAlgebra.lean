module

public import TruthMines.StrongCosmicCensorship.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Gauge Projection and `SO⁺(1, 3)` Boost-Invariant Null Bivector Algebra

Purely algebraic boost-uniform estimates for pulled-back double-null coframes `(w₀, ξ, e₂, e₃)`
in any nearly-Minkowski extension chart (`|G_inv a b - η⁻¹_{ab}| ≤ 1 / 500`):

1. `null_covector_norm_bounds4`: Every `G_inv`-null covector `ξ` satisfies
   `(125 / 63) (ξ 0)² ≤ ∑_a (ξ a)² ≤ (125 / 62) (ξ 0)²`; in particular `ξ ≠ 0 → ξ 0 ≠ 0`.
2. `spatialGaugeShift4`: Shifting `ê_A := e_A - (e_A 0 / ξ 0) ξ` projects `e_A` into `{0} × ℝ³`
   (`ê_A 0 = 0`) while preserving `ξ ∧ ê_A = ξ ∧ e_A` and `G_inv`-orthonormality identically.
3. `boost_invariant_null_bivector_bounds4`: The normalized simple null bivectors
   `Ŵ_A = (ξ 0)⁻¹ • (-ξ ∧ e_A)` satisfy `39 / 10 ≤ bivectorFrobSq4 Ŵ_A ≤ 41 / 10`,
   `|⟨Ŵ₂, Ŵ₃⟩_F| ≤ 1 / 20`, and principal Weyl contraction coefficient `≥ 30` across arbitrary
   `SO⁺(1, 3)` boosts (with zero square roots or trigonometric functions).
4. `coframe_time_monotone_and_boost_bounds4` and `boost_damped_curvature_contraction_lower4`:
   From the exact `(0, 0)` Gram identity `G 0 0 = 2 (w₀ 0)(ξ 0) + (e₂ 0)² + (e₃ 0)²`, we obtain
   strict monotonicity `-w₀ 0 > 0` whenever `G 0 0 < 0` and `ξ 0 > 0`, linear boost control
   `(e₂ 0)² + (e₃ 0)² ≤ -2 (w₀ 0)(ξ 0)`, and uniform `(1 + q)⁻⁴`-damped bounds on all
   non-principal orthonormal Riemann curvature blocks across `q ∈ [0, ∞)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Finset Matrix

namespace TruthMines.StrongCosmicCensorship

/-- Inverse Minkowski matrix `η⁻¹ = diag(-1, 1, 1, 1)` on `ℝ⁴`. -/
def minkowskiInvMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-1 : ℝ), 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma minkowskiInvMat4_apply (a b : Fin 4) :
    minkowskiInvMat4 a b =
      if a = 0 ∧ b = 0 then -1
      else if (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then 1
      else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Bilinear pairing `∑_{a,b} M a b * u a * v b` on `Fin 4 → ℝ`. -/
def covectorPair4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, M a b * u a * v b

lemma covectorPair4_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (u v : Fin 4 → ℝ) :
    covectorPair4 M u v = covectorPair4 M v u := by
  unfold covectorPair4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hab : M b a = M a b := by simpa [Matrix.IsSymm, Matrix.transpose_apply] using congrFun (congrFun hM a) b
  rw [hab]
  ring

lemma covectorPair4_sub_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u v w : Fin 4 → ℝ) (c : ℝ) :
    covectorPair4 M u (fun b => v b - c * w b) =
      covectorPair4 M u v - c * covectorPair4 M u w := by
  unfold covectorPair4
  simp only [Fin.sum_univ_four]
  ring

lemma covectorPair4_sub_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u v w : Fin 4 → ℝ) (c : ℝ) :
    covectorPair4 M (fun a => u a - c * v a) w =
      covectorPair4 M u w - c * covectorPair4 M v w := by
  unfold covectorPair4
  simp only [Fin.sum_univ_four]
  ring

/-- Simple null bivector `W_{ab} = -(ξ_a e_b - e_a ξ_b) = (-ξ ∧ e)_{ab}`. -/
def simpleNullBivector4 (ξ e : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => -(ξ a * e b - e a * ξ b)

/-- Normalized simple null bivector `Ŵ_{ab} = (ξ 0)⁻¹ W_{ab}`. -/
def normalizedNullBivector4 (ξ e : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => (ξ 0)⁻¹ * simpleNullBivector4 ξ e a b

/-- Spatial gauge projection `ê_a := e_a - (e_0 / ξ_0) ξ_a` killing the `0`-th component. -/
def spatialGaugeShift4 (ξ e : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun a => e a - (e 0 / ξ 0) * ξ a

lemma spatialGaugeShift4_zero {ξ e : Fin 4 → ℝ} (hξ0 : ξ 0 ≠ 0) :
    spatialGaugeShift4 ξ e 0 = 0 := by
  unfold spatialGaugeShift4
  field_simp [hξ0]
  ring

lemma simpleNullBivector4_spatialGaugeShift4 (ξ e : Fin 4 → ℝ) (a b : Fin 4) :
    simpleNullBivector4 ξ (spatialGaugeShift4 ξ e) a b = simpleNullBivector4 ξ e a b := by
  unfold simpleNullBivector4 spatialGaugeShift4
  ring

lemma normalizedNullBivector4_spatialGaugeShift4 (ξ e : Fin 4 → ℝ) (a b : Fin 4) :
    normalizedNullBivector4 ξ (spatialGaugeShift4 ξ e) a b = normalizedNullBivector4 ξ e a b := by
  unfold normalizedNullBivector4
  rw [simpleNullBivector4_spatialGaugeShift4]

/-- Exact Frobenius inner product identity for two simple bivectors:
`∑_{a,b} (-ξ ∧ u)_{ab} (-ξ ∧ v)_{ab} = 2 ((∑_a ξ_a²) (∑_b u_b v_b) - (∑_a ξ_a u_a) (∑_b ξ_b v_b))`. -/
lemma simpleNullBivector4_frobInner (ξ u v : Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, simpleNullBivector4 ξ u a b * simpleNullBivector4 ξ v a b) =
      2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, u b * v b) -
           (∑ a : Fin 4, ξ a * u a) * (∑ b : Fin 4, ξ b * v b)) := by
  unfold simpleNullBivector4
  simp only [Fin.sum_univ_four]
  ring

/-- Elementary Cauchy–Schwarz / AM-GM bound on a `4 × 4` perturbation bilinear form. -/
private lemma abs_perturbation_pair4 {G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ a b : Fin 4, |G_inv a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (u v : Fin 4 → ℝ) :
    |covectorPair4 G_inv u v - covectorPair4 minkowskiInvMat4 u v| ≤
      (1 / 500 : ℝ) * (∑ a : Fin 4, |u a|) * (∑ b : Fin 4, |v b|) := by
  have hdiff : covectorPair4 G_inv u v - covectorPair4 minkowskiInvMat4 u v =
      ∑ a : Fin 4, ∑ b : Fin 4, (G_inv a b - minkowskiInvMat4 a b) * (u a * v b) := by
    unfold covectorPair4
    simp only [Fin.sum_univ_four]
    ring
  rw [hdiff]
  calc
    |∑ a : Fin 4, ∑ b : Fin 4, (G_inv a b - minkowskiInvMat4 a b) * (u a * v b)|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(G_inv a b - minkowskiInvMat4 a b) * (u a * v b)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin 4, ∑ b : Fin 4, |G_inv a b - minkowskiInvMat4 a b| * (|u a| * |v b|) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [abs_mul, abs_mul]
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, (1 / 500 : ℝ) * (|u a| * |v b|) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_right (hclose a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (1 / 500 : ℝ) * (∑ a : Fin 4, |u a|) * (∑ b : Fin 4, |v b|) := by
          simp only [Fin.sum_univ_four]
          ring

private lemma sq_sum_abs4_le (u : Fin 4 → ℝ) :
    (∑ a : Fin 4, |u a|) ^ 2 ≤ 4 * ∑ a : Fin 4, (u a) ^ 2 := by
  simp only [Fin.sum_univ_four]
  have h0 := sq_abs (u 0)
  have h1 := sq_abs (u 1)
  have h2 := sq_abs (u 2)
  have h3 := sq_abs (u 3)
  nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|), sq_nonneg (|u 0| - |u 3|),
    sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|)]

private lemma sq_sum_abs3_spatial_le {u : Fin 4 → ℝ} (hu0 : u 0 = 0) :
    (∑ a : Fin 4, |u a|) ^ 2 ≤ 3 * ∑ a : Fin 4, (u a) ^ 2 := by
  simp only [Fin.sum_univ_four, hu0, abs_zero]
  have h1 := sq_abs (u 1)
  have h2 := sq_abs (u 2)
  have h3 := sq_abs (u 3)
  nlinarith [sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|)]

/-- Every `G_inv`-null covector `ξ` in a `(1/500)`-nearly-Minkowski metric satisfies two-sided
Euclidean norm bounds `(125 / 63) (ξ 0)² ≤ ∑_a (ξ a)² ≤ (125 / 62) (ξ 0)²`. -/
theorem null_covector_norm_bounds4 {G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ a b : Fin 4, |G_inv a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    {ξ : Fin 4 → ℝ} (hnull : covectorPair4 G_inv ξ ξ = 0) :
    (125 / 63 : ℝ) * (ξ 0) ^ 2 ≤ (∑ a : Fin 4, (ξ a) ^ 2) ∧
      (∑ a : Fin 4, (ξ a) ^ 2) ≤ (125 / 62 : ℝ) * (ξ 0) ^ 2 := by
  have hpert := abs_perturbation_pair4 hclose ξ ξ
  rw [hnull, zero_sub, abs_neg] at hpert
  have hsq4 := sq_sum_abs4_le ξ
  have hsum_nonneg : 0 ≤ ∑ a : Fin 4, |ξ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hpert2 : |covectorPair4 minkowskiInvMat4 ξ ξ| ≤ (1 / 125 : ℝ) * ∑ a : Fin 4, (ξ a) ^ 2 := by
    have : (1 / 500 : ℝ) * (∑ a : Fin 4, |ξ a|) * (∑ b : Fin 4, |ξ b|) =
        (1 / 500 : ℝ) * (∑ a : Fin 4, |ξ a|) ^ 2 := by ring
    linarith
  have hmink : covectorPair4 minkowskiInvMat4 ξ ξ =
      -(ξ 0) ^ 2 + ((ξ 1) ^ 2 + (ξ 2) ^ 2 + (ξ 3) ^ 2) := by
    unfold covectorPair4
    simp only [Fin.sum_univ_four, minkowskiInvMat4_apply]
    norm_num
    ring
  have htot : (∑ a : Fin 4, (ξ a) ^ 2) = (ξ 0) ^ 2 + ((ξ 1) ^ 2 + (ξ 2) ^ 2 + (ξ 3) ^ 2) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hmink] at hpert2
  have habs := abs_le.mp hpert2
  constructor <;> linarith

theorem null_covector_zero_ne_zero4 {G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ a b : Fin 4, |G_inv a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    {ξ : Fin 4 → ℝ} (hnull : covectorPair4 G_inv ξ ξ = 0) (hne : ∃ a : Fin 4, ξ a ≠ 0) :
    ξ 0 ≠ 0 := by
  intro h0
  have hupp := (null_covector_norm_bounds4 hclose hnull).2
  rw [h0] at hupp
  rcases hne with ⟨a, ha⟩
  have hpos : 0 < (ξ a) ^ 2 := sq_pos_of_ne_zero ha
  have hle : (ξ a) ^ 2 ≤ ∑ b : Fin 4, (ξ b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (ξ b)) (Finset.mem_univ a)
  linarith

/-- Uniform `SO⁺(1, 3)` boost-invariant Frobenius norm and near-orthogonality bounds for the two
normalized incoming null bivectors `Ŵ₁ = (ξ 0)⁻¹ (-ξ ∧ e₁)` and `Ŵ₂ = (ξ 0)⁻¹ (-ξ ∧ e₂)`. -/
theorem boost_invariant_null_bivector_bounds4 {G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : G_inv.IsSymm)
    (hclose : ∀ a b : Fin 4, |G_inv a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    {ξ e₁ e₂ : Fin 4 → ℝ} (hξ0 : ξ 0 ≠ 0)
    (hξξ : covectorPair4 G_inv ξ ξ = 0)
    (hξe₁ : covectorPair4 G_inv ξ e₁ = 0)
    (hξe₂ : covectorPair4 G_inv ξ e₂ = 0)
    (he₁₁ : covectorPair4 G_inv e₁ e₁ = 1)
    (he₂₂ : covectorPair4 G_inv e₂ e₂ = 1)
    (he₁₂ : covectorPair4 G_inv e₁ e₂ = 0) :
    let Ŵ₁ := normalizedNullBivector4 ξ e₁
    let Ŵ₂ := normalizedNullBivector4 ξ e₂
    (39 / 10 : ℝ) ≤ bivectorFrobSq4 Ŵ₁ ∧ bivectorFrobSq4 Ŵ₁ ≤ (41 / 10 : ℝ) ∧
    (39 / 10 : ℝ) ≤ bivectorFrobSq4 Ŵ₂ ∧ bivectorFrobSq4 Ŵ₂ ≤ (41 / 10 : ℝ) ∧
    |∑ a : Fin 4, ∑ b : Fin 4, Ŵ₁ a b * Ŵ₂ a b| ≤ (1 / 20 : ℝ) ∧
    (30 : ℝ) ≤ bivectorFrobSq4 Ŵ₁ ^ 2 + bivectorFrobSq4 Ŵ₂ ^ 2 -
      2 * (∑ a : Fin 4, ∑ b : Fin 4, Ŵ₁ a b * Ŵ₂ a b) ^ 2 := by
  set ê₁ := spatialGaugeShift4 ξ e₁
  set ê₂ := spatialGaugeShift4 ξ e₂
  have hê₁0 : ê₁ 0 = 0 := spatialGaugeShift4_zero hξ0
  have hê₂0 : ê₂ 0 = 0 := spatialGaugeShift4_zero hξ0
  have hξ_bounds := null_covector_norm_bounds4 hclose hξξ
  have hξ0_pos : 0 < (ξ 0) ^ 2 := sq_pos_of_ne_zero hξ0
  -- Verify G_inv-orthonormality of ê₁, ê₂ and G_inv-orthogonality to ξ
  have hG_ξê₁ : covectorPair4 G_inv ξ ê₁ = 0 := by
    change covectorPair4 G_inv ξ (fun b => e₁ b - (e₁ 0 / ξ 0) * ξ b) = 0
    rw [covectorPair4_sub_right, hξe₁, hξξ]; ring
  have hG_ξê₂ : covectorPair4 G_inv ξ ê₂ = 0 := by
    change covectorPair4 G_inv ξ (fun b => e₂ b - (e₂ 0 / ξ 0) * ξ b) = 0
    rw [covectorPair4_sub_right, hξe₂, hξξ]; ring
  have hG_ê₁₁ : covectorPair4 G_inv ê₁ ê₁ = 1 := by
    change covectorPair4 G_inv (fun a => e₁ a - (e₁ 0 / ξ 0) * ξ a) ê₁ = 1
    rw [covectorPair4_sub_left, hG_ξê₁]
    change covectorPair4 G_inv e₁ (fun b => e₁ b - (e₁ 0 / ξ 0) * ξ b) - _ = 1
    rw [covectorPair4_sub_right, he₁₁, covectorPair4_symm hsymm e₁ ξ, hξe₁]
    ring
  have hG_ê₂₂ : covectorPair4 G_inv ê₂ ê₂ = 1 := by
    change covectorPair4 G_inv (fun a => e₂ a - (e₂ 0 / ξ 0) * ξ a) ê₂ = 1
    rw [covectorPair4_sub_left, hG_ξê₂]
    change covectorPair4 G_inv e₂ (fun b => e₂ b - (e₂ 0 / ξ 0) * ξ b) - _ = 1
    rw [covectorPair4_sub_right, he₂₂, covectorPair4_symm hsymm e₂ ξ, hξe₂]
    ring
  have hG_ê₁₂ : covectorPair4 G_inv ê₁ ê₂ = 0 := by
    change covectorPair4 G_inv (fun a => e₁ a - (e₁ 0 / ξ 0) * ξ a) ê₂ = 0
    rw [covectorPair4_sub_left, hG_ξê₂]
    change covectorPair4 G_inv e₁ (fun b => e₂ b - (e₂ 0 / ξ 0) * ξ b) - _ = 0
    rw [covectorPair4_sub_right, he₁₂, covectorPair4_symm hsymm e₁ ξ, hξe₁]
    ring
  -- Helper: spatial Minkowski pairing equals Euclidean inner product when 0-th component vanishes
  have hmink_spatial : ∀ u v : Fin 4 → ℝ, v 0 = 0 →
      covectorPair4 minkowskiInvMat4 u v = ∑ a : Fin 4, u a * v a := by
    intro u v hv0
    unfold covectorPair4
    simp only [Fin.sum_univ_four, minkowskiInvMat4_apply, hv0]
    norm_num
  -- Euclidean norm bounds on ê₁ and ê₂: 500/503 ≤ ∑ (ê_A a)² ≤ 500/497
  have hê_norm : ∀ u : Fin 4 → ℝ, u 0 = 0 → covectorPair4 G_inv u u = 1 →
      (500 / 503 : ℝ) ≤ (∑ a : Fin 4, (u a) ^ 2) ∧
        (∑ a : Fin 4, (u a) ^ 2) ≤ (500 / 497 : ℝ) := by
    intro u hu0 hu1
    have hp := abs_perturbation_pair4 hclose u u
    rw [hu1, hmink_spatial u u hu0] at hp
    have hsq3 := sq_sum_abs3_spatial_le hu0
    have hsame : (∑ a : Fin 4, u a * u a) = ∑ a : Fin 4, (u a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsame] at hp
    have hp2 : |1 - ∑ a : Fin 4, (u a) ^ 2| ≤ (3 / 500 : ℝ) * ∑ a : Fin 4, (u a) ^ 2 := by
      have hrew : (1 / 500 : ℝ) * (∑ a : Fin 4, |u a|) * (∑ b : Fin 4, |u b|) =
          (1 / 500 : ℝ) * (∑ a : Fin 4, |u a|) ^ 2 := by ring
      linarith only [hp, hsq3, hrew]
    have habs := abs_le.mp hp2
    constructor <;> linarith only [habs.1, habs.2]
  have hê₁_b := hê_norm ê₁ hê₁0 hG_ê₁₁
  have hê₂_b := hê_norm ê₂ hê₂0 hG_ê₂₂
  -- Inner product bound |∑ ê₁ * ê₂| ≤ 3 / 497
  have hê₁₂_b : |∑ a : Fin 4, ê₁ a * ê₂ a| ≤ (3 / 497 : ℝ) := by
    have hp := abs_perturbation_pair4 hclose ê₁ ê₂
    rw [hG_ê₁₂, zero_sub, abs_neg, hmink_spatial ê₁ ê₂ hê₂0] at hp
    have h1 := sq_sum_abs3_spatial_le hê₁0
    have h2 := sq_sum_abs3_spatial_le hê₂0
    have hamgm : 2 * ((∑ a : Fin 4, |ê₁ a|) * (∑ b : Fin 4, |ê₂ b|)) ≤
        (∑ a : Fin 4, |ê₁ a|) ^ 2 + (∑ b : Fin 4, |ê₂ b|) ^ 2 := by
      nlinarith only [sq_nonneg ((∑ a : Fin 4, |ê₁ a|) - (∑ b : Fin 4, |ê₂ b|))]
    linarith only [hp, h1, h2, hamgm, hê₁_b.2, hê₂_b.2]
  -- Cross dot bound (∑ ξ * ê_A)² ≤ (1 / 10000) * (ξ 0)²
  have hξê_sq : ∀ u : Fin 4 → ℝ, u 0 = 0 → covectorPair4 G_inv ξ u = 0 →
      (∑ a : Fin 4, (u a) ^ 2) ≤ (500 / 497 : ℝ) →
      (∑ a : Fin 4, ξ a * u a) ^ 2 ≤ (1 / 10000 : ℝ) * (ξ 0) ^ 2 := by
    intro u hu0 hG0 hu_upp
    have hp := abs_perturbation_pair4 hclose ξ u
    rw [hG0, zero_sub, abs_neg, hmink_spatial ξ u hu0] at hp
    have hnn : 0 ≤ |∑ a : Fin 4, ξ a * u a| := abs_nonneg _
    have hsq_p : (∑ a : Fin 4, ξ a * u a) ^ 2 ≤
        ((1 / 500 : ℝ) * (∑ a : Fin 4, |ξ a|) * (∑ b : Fin 4, |u b|)) ^ 2 := by
      rw [← sq_abs (∑ a : Fin 4, ξ a * u a)]
      exact sq_le_sq' (by linarith only [hnn, hp]) hp
    have h4 := sq_sum_abs4_le ξ
    have h3 := sq_sum_abs3_spatial_le hu0
    have hprod : (∑ a : Fin 4, |ξ a|) ^ 2 * (∑ b : Fin 4, |u b|) ^ 2 ≤
        (4 * ((125 / 62 : ℝ) * (ξ 0) ^ 2)) * (3 * (500 / 497 : ℝ)) := by
      refine mul_le_mul (h4.trans (by linarith only [hξ_bounds.2]))
        (h3.trans (by linarith only [hu_upp])) (sq_nonneg _) (by positivity)
    have hrew : ((1 / 500 : ℝ) * (∑ a : Fin 4, |ξ a|) * (∑ b : Fin 4, |u b|)) ^ 2 =
        (1 / 250000 : ℝ) * ((∑ a : Fin 4, |ξ a|) ^ 2 * (∑ b : Fin 4, |u b|) ^ 2) := by ring
    linarith only [hsq_p, hprod, hrew, hξ0_pos]
  have hξê₁_sq := hξê_sq ê₁ hê₁0 hG_ξê₁ hê₁_b.2
  have hξê₂_sq := hξê_sq ê₂ hê₂0 hG_ξê₂ hê₂_b.2
  -- Relate bivectorFrobSq4 of normalizedNullBivector4 to simpleNullBivector4 of ê_A
  have hfrob_eq : ∀ e : Fin 4 → ℝ,
      bivectorFrobSq4 (normalizedNullBivector4 ξ e) =
        ((ξ 0) ^ 2)⁻¹ * (2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (spatialGaugeShift4 ξ e b) ^ 2) -
          (∑ a : Fin 4, ξ a * spatialGaugeShift4 ξ e a) ^ 2)) := by
    intro e
    unfold bivectorFrobSq4
    have hpull : (∑ a : Fin 4, ∑ b : Fin 4, (normalizedNullBivector4 ξ e a b) ^ 2) =
        ((ξ 0) ^ 2)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4,
          simpleNullBivector4 ξ (spatialGaugeShift4 ξ e) a b *
          simpleNullBivector4 ξ (spatialGaugeShift4 ξ e) a b := by
      simp only [normalizedNullBivector4, simpleNullBivector4_spatialGaugeShift4,
        Fin.sum_univ_four]
      ring
    rw [hpull, simpleNullBivector4_frobInner]
    have hsq_u : (∑ b : Fin 4, spatialGaugeShift4 ξ e b * spatialGaugeShift4 ξ e b) =
        ∑ b : Fin 4, (spatialGaugeShift4 ξ e b) ^ 2 :=
      Finset.sum_congr rfl fun b _ => by ring
    rw [hsq_u]
    ring
  have hW₁_frob := hfrob_eq e₁
  have hW₂_frob := hfrob_eq e₂
  have hW₁_lo : (39 / 10 : ℝ) ≤ bivectorFrobSq4 (normalizedNullBivector4 ξ e₁) := by
    rw [hW₁_frob]
    have hm : (125 / 63 : ℝ) * (ξ 0) ^ 2 * (500 / 503 : ℝ) ≤
        (∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₁ b) ^ 2) :=
      mul_le_mul hξ_bounds.1 hê₁_b.1 (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hnum : (39 / 10 : ℝ) * (ξ 0) ^ 2 ≤
        2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₁ b) ^ 2) -
          (∑ a : Fin 4, ξ a * ê₁ a) ^ 2) := by
      linarith only [hm, hξê₁_sq, hξ0_pos]
    exact (le_inv_mul_iff₀ hξ0_pos).mpr (by simpa [mul_comm] using hnum)
  have hW₁_hi : bivectorFrobSq4 (normalizedNullBivector4 ξ e₁) ≤ (41 / 10 : ℝ) := by
    rw [hW₁_frob]
    have hm : (∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₁ b) ^ 2) ≤
        (125 / 62 : ℝ) * (ξ 0) ^ 2 * (500 / 497 : ℝ) :=
      mul_le_mul hξ_bounds.2 hê₁_b.2 (Finset.sum_nonneg fun a _ => sq_nonneg _) (by positivity)
    have hsq_nn : 0 ≤ (∑ a : Fin 4, ξ a * ê₁ a) ^ 2 := sq_nonneg _
    have hnum : 2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₁ b) ^ 2) -
          (∑ a : Fin 4, ξ a * ê₁ a) ^ 2) ≤ (41 / 10 : ℝ) * (ξ 0) ^ 2 := by
      linarith only [hm, hsq_nn, hξ0_pos]
    exact (inv_mul_le_iff₀ hξ0_pos).mpr (by simpa [mul_comm] using hnum)
  have hW₂_lo : (39 / 10 : ℝ) ≤ bivectorFrobSq4 (normalizedNullBivector4 ξ e₂) := by
    rw [hW₂_frob]
    have hm : (125 / 63 : ℝ) * (ξ 0) ^ 2 * (500 / 503 : ℝ) ≤
        (∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₂ b) ^ 2) :=
      mul_le_mul hξ_bounds.1 hê₂_b.1 (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hnum : (39 / 10 : ℝ) * (ξ 0) ^ 2 ≤
        2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₂ b) ^ 2) -
          (∑ a : Fin 4, ξ a * ê₂ a) ^ 2) := by
      linarith only [hm, hξê₂_sq, hξ0_pos]
    exact (le_inv_mul_iff₀ hξ0_pos).mpr (by simpa [mul_comm] using hnum)
  have hW₂_hi : bivectorFrobSq4 (normalizedNullBivector4 ξ e₂) ≤ (41 / 10 : ℝ) := by
    rw [hW₂_frob]
    have hm : (∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₂ b) ^ 2) ≤
        (125 / 62 : ℝ) * (ξ 0) ^ 2 * (500 / 497 : ℝ) :=
      mul_le_mul hξ_bounds.2 hê₂_b.2 (Finset.sum_nonneg fun a _ => sq_nonneg _) (by positivity)
    have hsq_nn : 0 ≤ (∑ a : Fin 4, ξ a * ê₂ a) ^ 2 := sq_nonneg _
    have hnum : 2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, (ê₂ b) ^ 2) -
          (∑ a : Fin 4, ξ a * ê₂ a) ^ 2) ≤ (41 / 10 : ℝ) * (ξ 0) ^ 2 := by
      linarith only [hm, hsq_nn, hξ0_pos]
    exact (inv_mul_le_iff₀ hξ0_pos).mpr (by simpa [mul_comm] using hnum)
  have hcross : |∑ a : Fin 4, ∑ b : Fin 4,
      normalizedNullBivector4 ξ e₁ a b * normalizedNullBivector4 ξ e₂ a b| ≤ (1 / 20 : ℝ) := by
    have hpull : (∑ a : Fin 4, ∑ b : Fin 4,
        normalizedNullBivector4 ξ e₁ a b * normalizedNullBivector4 ξ e₂ a b) =
        ((ξ 0) ^ 2)⁻¹ * (2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, ê₁ b * ê₂ b) -
          (∑ a : Fin 4, ξ a * ê₁ a) * (∑ b : Fin 4, ξ b * ê₂ b))) := by
      have h12 : (∑ a : Fin 4, ∑ b : Fin 4,
          normalizedNullBivector4 ξ e₁ a b * normalizedNullBivector4 ξ e₂ a b) =
          ((ξ 0) ^ 2)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4,
            simpleNullBivector4 ξ ê₁ a b * simpleNullBivector4 ξ ê₂ a b := by
        simp only [ê₁, ê₂, normalizedNullBivector4, simpleNullBivector4_spatialGaugeShift4,
          Fin.sum_univ_four]
        ring
      rw [h12, simpleNullBivector4_frobInner]
    rw [hpull, abs_mul, abs_of_pos (inv_pos.mpr hξ0_pos)]
    have hprod_ξê : |(∑ a : Fin 4, ξ a * ê₁ a) * (∑ b : Fin 4, ξ b * ê₂ b)| ≤
        (1 / 10000 : ℝ) * (ξ 0) ^ 2 := by
      set A₁ := ∑ a : Fin 4, ξ a * ê₁ a
      set A₂ := ∑ b : Fin 4, ξ b * ê₂ b
      have ham : 2 * |A₁ * A₂| ≤ A₁ ^ 2 + A₂ ^ 2 := by
        rw [abs_mul]
        have hs1 := sq_abs A₁
        have hs2 := sq_abs A₂
        have hdiff := sq_nonneg (|A₁| - |A₂|)
        nlinarith only [hs1, hs2, hdiff]
      linarith only [ham, hξê₁_sq, hξê₂_sq]
    have hmain : |(∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, ê₁ b * ê₂ b)| ≤
        (125 / 62 : ℝ) * (ξ 0) ^ 2 * (3 / 497 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)]
      exact mul_le_mul hξ_bounds.2 hê₁₂_b (abs_nonneg _) (by positivity)
    have hnum : |2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, ê₁ b * ê₂ b) -
        (∑ a : Fin 4, ξ a * ê₁ a) * (∑ b : Fin 4, ξ b * ê₂ b))| ≤ (1 / 20 : ℝ) * (ξ 0) ^ 2 := by
      have htri : |2 * ((∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, ê₁ b * ê₂ b) -
          (∑ a : Fin 4, ξ a * ê₁ a) * (∑ b : Fin 4, ξ b * ê₂ b))| ≤
          2 * (|(∑ a : Fin 4, (ξ a) ^ 2) * (∑ b : Fin 4, ê₁ b * ê₂ b)| +
               |(∑ a : Fin 4, ξ a * ê₁ a) * (∑ b : Fin 4, ξ b * ê₂ b)|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      linarith only [htri, hmain, hprod_ξê, hξ0_pos]
    exact (inv_mul_le_iff₀ hξ0_pos).mpr (by simpa [mul_comm] using hnum)
  have hprin : (30 : ℝ) ≤
      bivectorFrobSq4 (normalizedNullBivector4 ξ e₁) ^ 2 +
      bivectorFrobSq4 (normalizedNullBivector4 ξ e₂) ^ 2 -
      2 * (∑ a : Fin 4, ∑ b : Fin 4,
        normalizedNullBivector4 ξ e₁ a b * normalizedNullBivector4 ξ e₂ a b) ^ 2 := by
    set C12 := ∑ a : Fin 4, ∑ b : Fin 4,
        normalizedNullBivector4 ξ e₁ a b * normalizedNullBivector4 ξ e₂ a b
    have hnn : 0 ≤ |C12| := abs_nonneg _
    have hcsq : C12 ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith only [hnn, hcross]) hcross
    have h1sq : (39 / 10 : ℝ) ^ 2 ≤ bivectorFrobSq4 (normalizedNullBivector4 ξ e₁) ^ 2 :=
      sq_le_sq' (by linarith only [hW₁_lo]) hW₁_lo
    have h2sq : (39 / 10 : ℝ) ^ 2 ≤ bivectorFrobSq4 (normalizedNullBivector4 ξ e₂) ^ 2 :=
      sq_le_sq' (by linarith only [hW₂_lo]) hW₂_lo
    linarith only [h1sq, h2sq, hcsq]
  exact ⟨hW₁_lo, hW₁_hi, hW₂_lo, hW₂_hi, hcross, hprin⟩

/-- Exact `(0, 0)` Gram decomposition `G 0 0 = 2 (w₀ 0)(ξ 0) + (e₁ 0)² + (e₂ 0)²` for any
double-null orthonormal coframe `G = w₀ ⊙ ξ + e₁ ⊗ e₁ + e₂ ⊗ e₂`, yielding strict time
monotonicity `-w₀ 0 > 0`, the monotone-`u` boost bound `(e₁ 0)² + (e₂ 0)² ≤ -2 (w₀ 0)(ξ 0)`,
and linear `1 + q` control of `|w₀ 0|`. -/
theorem coframe_time_monotone_and_boost_bounds4
    {G : Matrix (Fin 4) (Fin 4) ℝ} {w₀ ξ e₁ e₂ : Fin 4 → ℝ}
    (hG : ∀ a b : Fin 4, G a b = w₀ a * ξ b + ξ a * w₀ b + e₁ a * e₁ b + e₂ a * e₂ b)
    (hG00 : G 0 0 < 0) (hξ0 : 0 < ξ 0) :
    let q := (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2
    0 < -w₀ 0 ∧
      (e₁ 0) ^ 2 + (e₂ 0) ^ 2 ≤ 2 * (-w₀ 0) * (ξ 0) ∧
      q ≤ 2 * (-w₀ 0) / (ξ 0) ∧
      -w₀ 0 = (-G 0 0 + (ξ 0) ^ 2 * q) / (2 * ξ 0) := by
  have h00 : G 0 0 = 2 * (w₀ 0) * (ξ 0) + (e₁ 0) ^ 2 + (e₂ 0) ^ 2 := by
    have := hG 0 0
    linarith [show e₁ 0 * e₁ 0 = (e₁ 0) ^ 2 by ring, show e₂ 0 * e₂ 0 = (e₂ 0) ^ 2 by ring]
  have hsum_nn : 0 ≤ (e₁ 0) ^ 2 + (e₂ 0) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw0_pos : 0 < -w₀ 0 := by
    have : 2 * (w₀ 0) * (ξ 0) < 0 := by linarith
    nlinarith
  have hboost : (e₁ 0) ^ 2 + (e₂ 0) ^ 2 ≤ 2 * (-w₀ 0) * (ξ 0) := by linarith
  have hq_eq : (ξ 0) ^ 2 * ((e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2) = (e₁ 0) ^ 2 + (e₂ 0) ^ 2 := by
    field_simp [ne_of_gt hξ0]
  refine ⟨hw0_pos, hboost, ?_, ?_⟩
  · have hξ2 : 0 < (ξ 0) ^ 2 := sq_pos_of_pos hξ0
    rw [le_div_iff₀ hξ0]
    nlinarith
  · field_simp [ne_of_gt hξ0]
    linarith

/-- Exterior wedge bivector `(u ∧ v)_{ab} = u_a v_b - v_a u_b`. -/
def wedgeBivector4 (u v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => u a * v b - v a * u b

lemma bivectorFrobSq4_wedge_le (u v : Fin 4 → ℝ) :
    bivectorFrobSq4 (wedgeBivector4 u v) ≤
      2 * (∑ a : Fin 4, (u a) ^ 2) * (∑ b : Fin 4, (v b) ^ 2) := by
  have hid : bivectorFrobSq4 (wedgeBivector4 u v) =
      2 * ((∑ a : Fin 4, (u a) ^ 2) * (∑ b : Fin 4, (v b) ^ 2) -
        (∑ a : Fin 4, u a * v a) ^ 2) := by
    unfold bivectorFrobSq4 wedgeBivector4
    simp only [Fin.sum_univ_four]
    ring
  rw [hid]
  nlinarith only [sq_nonneg (∑ a : Fin 4, u a * v a)]

/-- Frobenius inner product `∑_{a,b} W_{ab} B_{ab}` on `4 × 4` matrices. -/
def bivectorInner4 (W B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, W a b * B a b

lemma sq_bivector_frobInner_le (W B : Matrix (Fin 4) (Fin 4) ℝ) :
    (bivectorInner4 W B) ^ 2 ≤ bivectorFrobSq4 W * bivectorFrobSq4 B := by
  unfold bivectorInner4 bivectorFrobSq4
  have hconv : ∀ f : Fin 4 → Fin 4 → ℝ,
      (∑ a : Fin 4, ∑ b : Fin 4, f a b) = ∑ p : Fin 4 × Fin 4, f p.1 p.2 := by
    intro f
    exact (Fintype.sum_prod_type fun p : Fin 4 × Fin 4 => f p.1 p.2).symm
  rw [hconv, hconv, hconv]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin 4 × Fin 4 => W p.1 p.2) (fun p : Fin 4 × Fin 4 => B p.1 p.2)

private lemma sum4_bivector_pair (W₁ W₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (W₂ a b * W₂ c d - W₁ a b * W₁ c d) * (B₁ a b * B₂ c d)) =
    bivectorInner4 W₂ B₁ * bivectorInner4 W₂ B₂ -
      bivectorInner4 W₁ B₁ * bivectorInner4 W₁ B₂ := by
  have hpt : ∀ a b c d : Fin 4,
      (W₂ a b * W₂ c d - W₁ a b * W₁ c d) * (B₁ a b * B₂ c d) =
      (W₂ a b * B₁ a b) * (W₂ c d * B₂ c d) - (W₁ a b * B₁ a b) * (W₁ c d * B₂ c d) :=
    fun _ _ _ _ => by ring
  have hprod4 : ∀ (F G : Fin 4 → Fin 4 → ℝ),
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b * G c d) =
      (∑ a : Fin 4, ∑ b : Fin 4, F a b) * (∑ c : Fin 4, ∑ d : Fin 4, G c d) := by
    intro F G
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hpt, Finset.sum_sub_distrib, hprod4, bivectorInner4]

private lemma sum4_bivector_sym_pair (W₁ W₂ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (W₂ a b * W₂ c d - W₁ a b * W₁ c d) * (B₁ a b * B₂ c d + B₂ a b * B₁ c d)) =
    2 * (bivectorInner4 W₂ B₁ * bivectorInner4 W₂ B₂ -
      bivectorInner4 W₁ B₁ * bivectorInner4 W₁ B₂) := by
  have hpt : ∀ a b c d : Fin 4,
      (W₂ a b * W₂ c d - W₁ a b * W₁ c d) * (B₁ a b * B₂ c d + B₂ a b * B₁ c d) =
      (W₂ a b * W₂ c d - W₁ a b * W₁ c d) * (B₁ a b * B₂ c d) +
      (W₂ a b * W₂ c d - W₁ a b * W₁ c d) * (B₂ a b * B₁ c d) :=
    fun _ _ _ _ => by ring
  simp only [hpt, Finset.sum_add_distrib, sum4_bivector_pair]
  ring

private lemma sum4_linear_decomp8 (s : ℝ)
    (K R_mat : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ)
    (F₁ F₂ F₃ F₄ F₅ F₆ F₇ F₈ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR : ∀ a b c d : Fin 4, R_mat a b c d =
      c₁ * F₁ a b c d + c₂ * F₂ a b c d + c₃ * F₃ a b c d + c₄ * F₄ a b c d +
      c₅ * F₅ a b c d + c₆ * F₆ a b c d + c₇ * F₇ a b c d + c₈ * F₈ a b c d) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, s * K a b c d * R_mat a b c d) =
    s * (c₁ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₁ a b c d) +
         c₂ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₂ a b c d) +
         c₃ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₃ a b c d) +
         c₄ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₄ a b c d) +
         c₅ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₅ a b c d) +
         c₆ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₆ a b c d) +
         c₇ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₇ a b c d) +
         c₈ * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * F₈ a b c d)) := by
  have h1 : ∀ a b c d : Fin 4, s * K a b c d * R_mat a b c d =
      (s * c₁) * (K a b c d * F₁ a b c d) +
      ((s * c₂) * (K a b c d * F₂ a b c d) +
      ((s * c₃) * (K a b c d * F₃ a b c d) +
      ((s * c₄) * (K a b c d * F₄ a b c d) +
      ((s * c₅) * (K a b c d * F₅ a b c d) +
      ((s * c₆) * (K a b c d * F₆ a b c d) +
      ((s * c₇) * (K a b c d * F₇ a b c d) +
       (s * c₈) * (K a b c d * F₈ a b c d))))))) := by
    intro a b c d; rw [hR a b c d]; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma bivectorInner4_normalized_wedge_self (ξ e : Fin 4 → ℝ) (hξ0 : ξ 0 ≠ 0) :
    bivectorInner4 (normalizedNullBivector4 ξ e) (wedgeBivector4 ξ e) =
      -(ξ 0) * bivectorFrobSq4 (normalizedNullBivector4 ξ e) := by
  simp only [bivectorInner4, bivectorFrobSq4, normalizedNullBivector4, simpleNullBivector4,
    wedgeBivector4, Fin.sum_univ_four]
  field_simp [hξ0]
  ring

private lemma bivectorInner4_normalized_wedge_other (ξ e₁ e₂ : Fin 4 → ℝ) (hξ0 : ξ 0 ≠ 0) :
    bivectorInner4 (normalizedNullBivector4 ξ e₂) (wedgeBivector4 ξ e₁) =
      -(ξ 0) * bivectorInner4 (normalizedNullBivector4 ξ e₁) (normalizedNullBivector4 ξ e₂) := by
  simp only [bivectorInner4, normalizedNullBivector4, simpleNullBivector4,
    wedgeBivector4, Fin.sum_univ_four]
  field_simp [hξ0]
  ring

private lemma bivectorInner4_comm (W₁ W₂ : Matrix (Fin 4) (Fin 4) ℝ) :
    bivectorInner4 W₁ W₂ = bivectorInner4 W₂ W₁ := by
  simp only [bivectorInner4, mul_comm]

private lemma wedge_frob_bound_helper {u v : Fin 4 → ℝ} {A B C : ℝ}
    (hA : 0 ≤ A)
    (hu : (∑ a : Fin 4, (u a) ^ 2) ≤ A) (hv : (∑ b : Fin 4, (v b) ^ 2) ≤ B)
    (hAB : 2 * (A * B) ≤ C ^ 2) :
    bivectorFrobSq4 (wedgeBivector4 u v) ≤ C ^ 2 := by
  have h1 := bivectorFrobSq4_wedge_le u v
  have h2 : (∑ a : Fin 4, (u a) ^ 2) * (∑ b : Fin 4, (v b) ^ 2) ≤ A * B :=
    mul_le_mul hu hv (Finset.sum_nonneg fun a _ => sq_nonneg _) hA
  linarith

private lemma poly_mq_bounds (M q : ℝ) (hM : 1 ≤ M) (hq : 0 ≤ q) :
    2 * ((3 * M ^ 2 * (1 + q) ^ 2) * (3 * M ^ 2)) ≤ (5 * M ^ 2 * (1 + q) ^ 2) ^ 2 ∧
    2 * ((3 * M ^ 2 * (1 + q) ^ 2) * (8 * M ^ 2 * (1 + q))) ≤ (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 ∧
    2 * ((8 * M ^ 2 * (1 + q)) * (8 * M ^ 2 * (1 + q))) ≤ (12 * M ^ 2 * (1 + q) ^ 2) ^ 2 ∧
    2 * ((3 * M ^ 2) * (8 * M ^ 2 * (1 + q))) ≤ (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 := by
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have h1q : 1 ≤ 1 + q := by linarith
  have h1q2_ge1 : 1 ≤ (1 + q) ^ 2 := by nlinarith
  have h24 : (1 + q) ^ 2 ≤ (1 + q) ^ 4 := by
    have := mul_le_mul_of_nonneg_left h1q2_ge1 (show 0 ≤ (1 + q) ^ 2 by positivity); linarith
  have h34 : (1 + q) ^ 3 ≤ (1 + q) ^ 4 := by
    have := mul_le_mul_of_nonneg_left h1q (show 0 ≤ (1 + q) ^ 3 by positivity); linarith
  have h14 : 1 + q ≤ (1 + q) ^ 4 := by
    have : 1 + q ≤ (1 + q) ^ 2 := by nlinarith
    linarith
  have s1 := mul_le_mul_of_nonneg_left h24 hM4
  have s2 := mul_le_mul_of_nonneg_left h34 hM4
  have s3 := mul_le_mul_of_nonneg_left h14 hM4
  have n1 : 0 ≤ M ^ 4 * (1 + q) ^ 2 := by positivity
  have n2 : 0 ≤ M ^ 4 * (1 + q) ^ 3 := by positivity
  have n3 : 0 ≤ M ^ 4 * (1 + q) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [show 2 * ((3 * M ^ 2 * (1 + q) ^ 2) * (3 * M ^ 2)) = 18 * (M ^ 4 * (1 + q) ^ 2) by ring,
              show (5 * M ^ 2 * (1 + q) ^ 2) ^ 2 = 25 * (M ^ 4 * (1 + q) ^ 4) by ring]
  · linarith [show 2 * ((3 * M ^ 2 * (1 + q) ^ 2) * (8 * M ^ 2 * (1 + q))) = 48 * (M ^ 4 * (1 + q) ^ 3) by ring,
              show (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 = 49 * (M ^ 4 * (1 + q) ^ 4) by ring]
  · linarith [show 2 * ((8 * M ^ 2 * (1 + q)) * (8 * M ^ 2 * (1 + q))) = 128 * (M ^ 4 * (1 + q) ^ 2) by ring,
              show (12 * M ^ 2 * (1 + q) ^ 2) ^ 2 = 144 * (M ^ 4 * (1 + q) ^ 4) by ring]
  · linarith [show 2 * ((3 * M ^ 2) * (8 * M ^ 2 * (1 + q))) = 48 * (M ^ 4 * (1 + q)) by ring,
              show (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 = 49 * (M ^ 4 * (1 + q) ^ 4) by ring]

private lemma rem_term_lower (M q r x k : ℝ) (_hM : 0 ≤ M) (_hq : 0 ≤ q)
    (hk : (41 / 5 : ℝ) * k ^ 2 ≤ 1200)
    (hx : |x| ≤ (41 / 5 : ℝ) * ((k * M ^ 2 * (1 + q) ^ 2) * (k * M ^ 2 * (1 + q) ^ 2))) :
    -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r| ≤ r * x := by
  have h1 : -(|r| * |x|) ≤ r * x := by rw [← abs_mul]; exact neg_abs_le (r * x)
  have h2 : |r| * |x| ≤ |r| * ((41 / 5 : ℝ) * k ^ 2 * (M ^ 4 * (1 + q) ^ 4)) := by
    have hx' : |x| ≤ (41 / 5 : ℝ) * k ^ 2 * (M ^ 4 * (1 + q) ^ 4) := by
      linarith [hx, show (41 / 5 : ℝ) * ((k * M ^ 2 * (1 + q) ^ 2) * (k * M ^ 2 * (1 + q) ^ 2)) =
        (41 / 5 : ℝ) * k ^ 2 * (M ^ 4 * (1 + q) ^ 4) by ring]
    exact mul_le_mul_of_nonneg_left hx' (abs_nonneg r)
  have h3 : (41 / 5 : ℝ) * k ^ 2 * (M ^ 4 * (1 + q) ^ 4) ≤ 1200 * (M ^ 4 * (1 + q) ^ 4) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg r)
  linarith

private lemma rem_term_lower2 (M q r x k : ℝ) (_hM : 0 ≤ M) (_hq : 0 ≤ q)
    (hk : 2 * ((41 / 5 : ℝ) * k ^ 2) ≤ 1200)
    (hx : |x| ≤ (41 / 5 : ℝ) * ((k * M ^ 2 * (1 + q) ^ 2) * (k * M ^ 2 * (1 + q) ^ 2))) :
    -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r| ≤ r * (2 * x) := by
  have hx2 : |2 * x| ≤ 2 * ((41 / 5 : ℝ) * ((k * M ^ 2 * (1 + q) ^ 2) * (k * M ^ 2 * (1 + q) ^ 2))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have h1 : -(|r| * |2 * x|) ≤ r * (2 * x) := by rw [← abs_mul]; exact neg_abs_le (r * (2 * x))
  have h2 : |r| * |2 * x| ≤ |r| * (2 * ((41 / 5 : ℝ) * k ^ 2) * (M ^ 4 * (1 + q) ^ 4)) := by
    have hx' : |2 * x| ≤ 2 * ((41 / 5 : ℝ) * k ^ 2) * (M ^ 4 * (1 + q) ^ 4) := by
      linarith [hx2, show 2 * ((41 / 5 : ℝ) * ((k * M ^ 2 * (1 + q) ^ 2) * (k * M ^ 2 * (1 + q) ^ 2))) =
        2 * ((41 / 5 : ℝ) * k ^ 2) * (M ^ 4 * (1 + q) ^ 4) by ring]
    exact mul_le_mul_of_nonneg_left hx' (abs_nonneg r)
  have h3 : 2 * ((41 / 5 : ℝ) * k ^ 2) * (M ^ 4 * (1 + q) ^ 4) ≤ 1200 * (M ^ 4 * (1 + q) ^ 4) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg r)
  linarith

private lemma combine_7_lower
    (ξ₀ q M R₁₃₁₃ r₁ r₂ r₃ r₄ r₅ r₆ P₁ P₂ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ)
    (hq : 0 ≤ q)
    (hP : 30 * ξ₀ ^ 2 * R₁₃₁₃ ≤ P₁ + P₂)
    (h1 : -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r₁| ≤ t₁)
    (h2 : -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r₂| ≤ t₂)
    (h3 : -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r₃| ≤ t₃)
    (h4 : -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r₄| ≤ t₄)
    (h5 : -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r₅| ≤ t₅)
    (h6 : -(1200 * (M ^ 4 * (1 + q) ^ 4)) * |r₆| ≤ t₆) :
    30 * ξ₀ ^ 2 / (1 + q) ^ 4 * R₁₃₁₃ -
      (1200 * M ^ 4) * (|r₁| + |r₂| + |r₃| + |r₄| + |r₅| + |r₆|) ≤
    (1 + q)⁻¹ ^ 4 * (t₁ + t₂ + t₃ + P₁ + P₂ + t₄ + t₅ + t₆) := by
  have h1q_pos : 0 < 1 + q := by linarith
  have h1q4_pos : 0 < (1 + q) ^ 4 := by positivity
  have hsum : 30 * ξ₀ ^ 2 * R₁₃₁₃ -
      1200 * M ^ 4 * (1 + q) ^ 4 * (|r₁| + |r₂| + |r₃| + |r₄| + |r₅| + |r₆|) ≤
      t₁ + t₂ + t₃ + P₁ + P₂ + t₄ + t₅ + t₆ := by
    linarith
  have heq : 30 * ξ₀ ^ 2 / (1 + q) ^ 4 * R₁₃₁₃ -
      (1200 * M ^ 4) * (|r₁| + |r₂| + |r₃| + |r₄| + |r₅| + |r₆|) =
      (1 + q)⁻¹ ^ 4 *
        (30 * ξ₀ ^ 2 * R₁₃₁₃ -
          1200 * M ^ 4 * (1 + q) ^ 4 * (|r₁| + |r₂| + |r₃| + |r₄| + |r₅| + |r₆|)) := by
    rw [inv_pow]
    field_simp [ne_of_gt h1q4_pos]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Explicit boost-uniform remainder constant on a fixed observer range `[b_min, b_max]`. -/
def boostRemainderConst4 (b_min b_max : ℝ) : ℝ :=
  1200 * (1 + b_min⁻¹ + b_max) ^ 4

/-- Pointwise `(1 + q)⁻⁴`-damped Weyl curvature contraction lower bound across arbitrary
`SO⁺(1, 3)` boosts `q ∈ [0, ∞)` on `[b_min, b_max]`: the principal Weyl tidal block `R₁₃₁₃ ≥ 0`
(`R₁₂₁₂ = -R₁₃₁₃`) contributes at least `30 (ξ 0)² (1 + q)⁻⁴ R₁₃₁₃`, while all six remaining
orthonormal curvature blocks are uniformly bounded by `boostRemainderConst4 b_min b_max`
independently of `q`. -/
theorem boost_damped_orthonormal_curvature_lower4
    {G G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : G_inv.IsSymm)
    (hclose : ∀ a b : Fin 4, |G_inv a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    {w₀ ξ e₁ e₂ : Fin 4 → ℝ}
    (hG : ∀ a b : Fin 4, G a b = w₀ a * ξ b + ξ a * w₀ b + e₁ a * e₁ b + e₂ a * e₂ b)
    (hG00_lo : (-2 : ℝ) ≤ G 0 0) (hG00_hi : G 0 0 < 0)
    {b_min b_max : ℝ} (hb_min : 0 < b_min) (hξ_lo : b_min ≤ ξ 0) (hξ_hi : ξ 0 ≤ b_max)
    (hw₀₀ : covectorPair4 G_inv w₀ w₀ = 0)
    (hξξ : covectorPair4 G_inv ξ ξ = 0)
    (hξe₁ : covectorPair4 G_inv ξ e₁ = 0)
    (hξe₂ : covectorPair4 G_inv ξ e₂ = 0)
    (he₁₁ : covectorPair4 G_inv e₁ e₁ = 1)
    (he₂₂ : covectorPair4 G_inv e₂ e₂ = 1)
    (he₁₂ : covectorPair4 G_inv e₁ e₂ = 0)
    {R₀₁₀₁ R₀₂₀₂ R₀₃₀₃ R₁₃₁₃ R₂₃₂₃ R₀₂₁₂ R₀₃₁₃ : ℝ} (hR_nn : 0 ≤ R₁₃₁₃)
    {R_mat : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR_decomp : ∀ a b c d : Fin 4,
      R_mat a b c d =
        R₀₁₀₁ * (wedgeBivector4 w₀ ξ a b * wedgeBivector4 w₀ ξ c d) +
        R₀₂₀₂ * (wedgeBivector4 w₀ e₁ a b * wedgeBivector4 w₀ e₁ c d) +
        R₀₃₀₃ * (wedgeBivector4 w₀ e₂ a b * wedgeBivector4 w₀ e₂ c d) +
        (-R₁₃₁₃) * (wedgeBivector4 ξ e₁ a b * wedgeBivector4 ξ e₁ c d) +
        R₁₃₁₃ * (wedgeBivector4 ξ e₂ a b * wedgeBivector4 ξ e₂ c d) +
        R₂₃₂₃ * (wedgeBivector4 e₁ e₂ a b * wedgeBivector4 e₁ e₂ c d) +
        R₀₂₁₂ * (wedgeBivector4 w₀ e₁ a b * wedgeBivector4 ξ e₁ c d +
                 wedgeBivector4 ξ e₁ a b * wedgeBivector4 w₀ e₁ c d) +
        R₀₃₁₃ * (wedgeBivector4 w₀ e₂ a b * wedgeBivector4 ξ e₂ c d +
                 wedgeBivector4 ξ e₂ a b * wedgeBivector4 w₀ e₂ c d)) :
    let q := (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2
    let Ŵ₁ := normalizedNullBivector4 ξ e₁
    let Ŵ₂ := normalizedNullBivector4 ξ e₂
    30 * (ξ 0) ^ 2 / (1 + q) ^ 4 * R₁₃₁₃ -
      boostRemainderConst4 b_min b_max *
        (|R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃|) ≤
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (1 + q)⁻¹ ^ 4 * (Ŵ₂ a b * Ŵ₂ c d - Ŵ₁ a b * Ŵ₁ c d) * R_mat a b c d := by
  have hξ0_pos : 0 < ξ 0 := lt_of_lt_of_le hb_min hξ_lo
  have hξ0_ne : ξ 0 ≠ 0 := ne_of_gt hξ0_pos
  have hb_max_pos : 0 < b_max := lt_of_lt_of_le hξ0_pos hξ_hi
  set q := (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2
  have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1q_pos : 0 < 1 + q := by linarith only [hq_nn]
  have h1q_ge1 : (1 : ℝ) ≤ 1 + q := by linarith only [hq_nn]
  set Ŵ₁ := normalizedNullBivector4 ξ e₁
  set Ŵ₂ := normalizedNullBivector4 ξ e₂
  have hbiv := boost_invariant_null_bivector_bounds4 hsymm hclose hξ0_ne
    hξξ hξe₁ hξe₂ he₁₁ he₂₂ he₁₂
  -- Principal terms: wedgeBivector4 ξ e_A = -(ξ 0) • Ŵ_A
  have hB₁₂_I₁ : bivectorInner4 Ŵ₁ (wedgeBivector4 ξ e₁) = -(ξ 0) * bivectorFrobSq4 Ŵ₁ :=
    bivectorInner4_normalized_wedge_self ξ e₁ hξ0_ne
  have hB₁₃_I₂ : bivectorInner4 Ŵ₂ (wedgeBivector4 ξ e₂) = -(ξ 0) * bivectorFrobSq4 Ŵ₂ :=
    bivectorInner4_normalized_wedge_self ξ e₂ hξ0_ne
  have hB₁₂_I₂ : bivectorInner4 Ŵ₂ (wedgeBivector4 ξ e₁) = -(ξ 0) * bivectorInner4 Ŵ₁ Ŵ₂ :=
    bivectorInner4_normalized_wedge_other ξ e₁ e₂ hξ0_ne
  have hB₁₃_I₁ : bivectorInner4 Ŵ₁ (wedgeBivector4 ξ e₂) = -(ξ 0) * bivectorInner4 Ŵ₁ Ŵ₂ := by
    rw [bivectorInner4_normalized_wedge_other ξ e₂ e₁ hξ0_ne, bivectorInner4_comm Ŵ₂ Ŵ₁]
  -- Norm bounds on ξ, w₀, e₁, e₂ in terms of (1 + q) and M := 1 + b_min⁻¹ + b_max
  set M := 1 + b_min⁻¹ + b_max
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have : 0 ≤ b_min⁻¹ + b_max := add_nonneg (inv_nonneg.mpr (le_of_lt hb_min)) (le_of_lt hb_max_pos)
    linarith
  have hξ_norm : (∑ a : Fin 4, (ξ a) ^ 2) ≤ 3 * M ^ 2 := by
    have h1 := (null_covector_norm_bounds4 hclose hξξ).2
    have h2 : ξ 0 ≤ M := by
      have : 0 ≤ 1 + b_min⁻¹ := by positivity
      linarith
    have h3 : (ξ 0) ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) h2
    have h4 : 0 ≤ (ξ 0) ^ 2 := sq_nonneg _
    linarith only [h1, h3, h4]
  have hw₀_norm : (∑ a : Fin 4, (w₀ a) ^ 2) ≤ 3 * M ^ 2 * (1 + q) ^ 2 := by
    have h1 := (null_covector_norm_bounds4 hclose hw₀₀).2
    have hmon := coframe_time_monotone_and_boost_bounds4 hG hG00_hi hξ0_pos
    have hw0_pos : 0 < -w₀ 0 := hmon.1
    have hw0_eq : -w₀ 0 = (-G 0 0 + (ξ 0) ^ 2 * q) / (2 * ξ 0) := hmon.2.2.2
    have hbinv : (ξ 0)⁻¹ ≤ b_min⁻¹ := inv_anti₀ hb_min hξ_lo
    have hw0_le : -w₀ 0 ≤ M * (1 + q) := by
      rw [hw0_eq]
      have hdiv : (-G 0 0 + (ξ 0) ^ 2 * q) / (2 * ξ 0) =
          (-G 0 0 / 2) * (ξ 0)⁻¹ + (ξ 0 / 2) * q := by
        field_simp [hξ0_ne]
      rw [hdiv]
      have hg2 : -G 0 0 / 2 ≤ 1 := by linarith only [hG00_lo]
      have hterm1 : (-G 0 0 / 2) * (ξ 0)⁻¹ ≤ b_min⁻¹ := by
        calc (-G 0 0 / 2) * (ξ 0)⁻¹ ≤ 1 * (ξ 0)⁻¹ :=
              mul_le_mul_of_nonneg_right hg2 (inv_nonneg.mpr (le_of_lt hξ0_pos))
          _ ≤ b_min⁻¹ := by linarith only [hbinv]
      have hterm2 : (ξ 0 / 2) * q ≤ b_max * q := by
        have : ξ 0 / 2 ≤ b_max := by linarith only [hξ_hi, hb_max_pos]
        exact mul_le_mul_of_nonneg_right this hq_nn
      have hmul_M : M * (1 + q) = 1 + b_min⁻¹ + b_max + q + b_min⁻¹ * q + b_max * q := by
        simp only [M]; ring
      have hbinv_nn : 0 ≤ b_min⁻¹ := inv_nonneg.mpr (le_of_lt hb_min)
      have hbinv_q_nn : 0 ≤ b_min⁻¹ * q := mul_nonneg hbinv_nn hq_nn
      linarith only [hterm1, hterm2, hmul_M, hq_nn, hb_max_pos, hbinv_q_nn]
    have hw0_sq : (w₀ 0) ^ 2 ≤ M ^ 2 * (1 + q) ^ 2 := by
      have : (-w₀ 0) ^ 2 ≤ (M * (1 + q)) ^ 2 :=
        sq_le_sq' (by linarith only [hw0_pos, hw0_le]) hw0_le
      linarith [show (-w₀ 0) ^ 2 = (w₀ 0) ^ 2 by ring,
        show (M * (1 + q)) ^ 2 = M ^ 2 * (1 + q) ^ 2 by ring]
    have hw0_sq_nn : 0 ≤ (w₀ 0) ^ 2 := sq_nonneg _
    linarith only [h1, hw0_sq, hw0_sq_nn]
  have he_norm : ∀ e : Fin 4 → ℝ,
      covectorPair4 G_inv ξ e = 0 → covectorPair4 G_inv e e = 1 →
      (e 0 / ξ 0) ^ 2 ≤ q →
      (∑ a : Fin 4, (e a) ^ 2) ≤ 8 * M ^ 2 * (1 + q) := by
    intro e hξe hee hlam_q
    set ê := spatialGaugeShift4 ξ e
    have hê0 : ê 0 = 0 := spatialGaugeShift4_zero hξ0_ne
    have hG_ξê : covectorPair4 G_inv ξ ê = 0 := by
      change covectorPair4 G_inv ξ (fun b => e b - (e 0 / ξ 0) * ξ b) = 0
      rw [covectorPair4_sub_right, hξe, hξξ]; ring
    have hG_êê : covectorPair4 G_inv ê ê = 1 := by
      change covectorPair4 G_inv (fun a => e a - (e 0 / ξ 0) * ξ a) ê = 1
      rw [covectorPair4_sub_left, hG_ξê]
      change covectorPair4 G_inv e (fun b => e b - (e 0 / ξ 0) * ξ b) - _ = 1
      rw [covectorPair4_sub_right, hee, covectorPair4_symm hsymm e ξ, hξe]; ring
    have hp := abs_perturbation_pair4 hclose ê ê
    have hmink : covectorPair4 minkowskiInvMat4 ê ê = ∑ a : Fin 4, (ê a) ^ 2 := by
      unfold covectorPair4
      simp only [Fin.sum_univ_four, minkowskiInvMat4_apply, hê0]
      norm_num
      ring
    rw [hG_êê, hmink] at hp
    have hsq3 := sq_sum_abs3_spatial_le hê0
    have hrew : (1 / 500 : ℝ) * (∑ a : Fin 4, |ê a|) * (∑ b : Fin 4, |ê b|) =
        (1 / 500 : ℝ) * (∑ a : Fin 4, |ê a|) ^ 2 := by ring
    have hê_upp : (∑ a : Fin 4, (ê a) ^ 2) ≤ 2 := by
      have hp2 : |1 - ∑ a : Fin 4, (ê a) ^ 2| ≤ (3 / 500 : ℝ) * ∑ a : Fin 4, (ê a) ^ 2 := by
        linarith only [hp, hsq3, hrew]
      linarith [(abs_le.mp hp2).1]
    have hdecomp : ∀ a : Fin 4, (e a) ^ 2 ≤ 2 * (ê a) ^ 2 + 2 * ((e 0 / ξ 0) ^ 2 * (ξ a) ^ 2) := by
      intro a
      have hea : e a = ê a + (e 0 / ξ 0) * ξ a := by simp [ê, spatialGaugeShift4]
      rw [hea]
      nlinarith only [sq_nonneg (ê a - (e 0 / ξ 0) * ξ a)]
    have hsum_le : (∑ a : Fin 4, (e a) ^ 2) ≤
        2 * (∑ a : Fin 4, (ê a) ^ 2) + 2 * (e 0 / ξ 0) ^ 2 * (∑ a : Fin 4, (ξ a) ^ 2) := by
      calc (∑ a : Fin 4, (e a) ^ 2)
          ≤ ∑ a : Fin 4, (2 * (ê a) ^ 2 + 2 * ((e 0 / ξ 0) ^ 2 * (ξ a) ^ 2)) :=
            Finset.sum_le_sum fun a _ => hdecomp a
        _ = 2 * (∑ a : Fin 4, (ê a) ^ 2) + 2 * (e 0 / ξ 0) ^ 2 * (∑ a : Fin 4, (ξ a) ^ 2) := by
            simp only [Fin.sum_univ_four]; ring
    have hlam_ξ : (e 0 / ξ 0) ^ 2 * (∑ a : Fin 4, (ξ a) ^ 2) ≤ q * (3 * M ^ 2) :=
      mul_le_mul hlam_q hξ_norm (Finset.sum_nonneg fun a _ => sq_nonneg _) hq_nn
    have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith only [hM_ge1]
    nlinarith only [hsum_le, hê_upp, hlam_ξ, hM2, hq_nn]
  have he₁_norm : (∑ a : Fin 4, (e₁ a) ^ 2) ≤ 8 * M ^ 2 * (1 + q) :=
    he_norm e₁ hξe₁ he₁₁ (by simp only [q]; linarith [sq_nonneg (e₂ 0 / ξ 0)])
  have he₂_norm : (∑ a : Fin 4, (e₂ a) ^ 2) ≤ 8 * M ^ 2 * (1 + q) :=
    he_norm e₂ hξe₂ he₂₂ (by simp only [q]; linarith [sq_nonneg (e₁ 0 / ξ 0)])
  -- Bound |I₂ B₁ * I₂ B₂ - I₁ B₁ * I₁ B₂| ≤ 9 * √(bivectorFrobSq4 B₁ * bivectorFrobSq4 B₂) via AM-GM / square!
  have hD_bound : ∀ B₁ B₂ : Matrix (Fin 4) (Fin 4) ℝ, ∀ K₁ K₂ : ℝ,
      0 ≤ K₁ → 0 ≤ K₂ →
      bivectorFrobSq4 B₁ ≤ K₁ ^ 2 → bivectorFrobSq4 B₂ ≤ K₂ ^ 2 →
      |bivectorInner4 Ŵ₂ B₁ * bivectorInner4 Ŵ₂ B₂ -
       bivectorInner4 Ŵ₁ B₁ * bivectorInner4 Ŵ₁ B₂| ≤ (41 / 5 : ℝ) * (K₁ * K₂) := by
    intro B₁ B₂ K₁ K₂ hK₁ hK₂ hB₁ hB₂
    have hI_bound : ∀ W : Matrix (Fin 4) (Fin 4) ℝ, bivectorFrobSq4 W ≤ (41 / 10 : ℝ) →
        ∀ B : Matrix (Fin 4) (Fin 4) ℝ, ∀ K : ℝ, 0 ≤ K → bivectorFrobSq4 B ≤ K ^ 2 →
        (bivectorInner4 W B) ^ 2 ≤ (41 / 10 : ℝ) * K ^ 2 := by
      intro W hW B K _ hB
      exact (sq_bivector_frobInner_le W B).trans
        (mul_le_mul hW hB (by unfold bivectorFrobSq4; positivity) (by norm_num))
    have hprod_abs : ∀ x y : ℝ, x ^ 2 ≤ (41 / 10 : ℝ) * K₁ ^ 2 →
        y ^ 2 ≤ (41 / 10 : ℝ) * K₂ ^ 2 → |x * y| ≤ (41 / 10 : ℝ) * (K₁ * K₂) := by
      intro x y hx hy
      have hxy : (x * y) ^ 2 ≤ ((41 / 10 : ℝ) * (K₁ * K₂)) ^ 2 := by
        calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
          _ ≤ ((41 / 10 : ℝ) * K₁ ^ 2) * ((41 / 10 : ℝ) * K₂ ^ 2) :=
              mul_le_mul hx hy (sq_nonneg _) (by positivity)
          _ = ((41 / 10 : ℝ) * (K₁ * K₂)) ^ 2 := by ring
      have hc_nn : 0 ≤ (41 / 10 : ℝ) * (K₁ * K₂) := by positivity
      exact abs_le.mpr (abs_le_of_sq_le_sq' hxy hc_nn)
    have hp2 := hprod_abs (bivectorInner4 Ŵ₂ B₁) (bivectorInner4 Ŵ₂ B₂)
      (hI_bound Ŵ₂ hbiv.2.2.2.1 B₁ K₁ hK₁ hB₁) (hI_bound Ŵ₂ hbiv.2.2.2.1 B₂ K₂ hK₂ hB₂)
    have hp1 := hprod_abs (bivectorInner4 Ŵ₁ B₁) (bivectorInner4 Ŵ₁ B₂)
      (hI_bound Ŵ₁ hbiv.2.1 B₁ K₁ hK₁ hB₁) (hI_bound Ŵ₁ hbiv.2.1 B₂ K₂ hK₂ hB₂)
    have htri := abs_sub (bivectorInner4 Ŵ₂ B₁ * bivectorInner4 Ŵ₂ B₂)
      (bivectorInner4 Ŵ₁ B₁ * bivectorInner4 Ŵ₁ B₂)
    linarith only [htri, hp2, hp1]
  -- Explicit K bounds for each of the 6 wedge bivectors (all ≤ C * M² * (1 + q)²!)
  have hM_nn : 0 ≤ M := le_trans zero_le_one hM_ge1
  have hpoly := poly_mq_bounds M q hM_ge1 hq_nn
  have hA_w0 : 0 ≤ 3 * M ^ 2 * (1 + q) ^ 2 := by positivity
  have hA_e : 0 ≤ 8 * M ^ 2 * (1 + q) := by positivity
  have hA_xi : 0 ≤ 3 * M ^ 2 := by positivity
  have hB01_frob : bivectorFrobSq4 (wedgeBivector4 w₀ ξ) ≤ (5 * M ^ 2 * (1 + q) ^ 2) ^ 2 :=
    wedge_frob_bound_helper hA_w0 hw₀_norm hξ_norm hpoly.1
  have hB02_frob : bivectorFrobSq4 (wedgeBivector4 w₀ e₁) ≤ (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 :=
    wedge_frob_bound_helper hA_w0 hw₀_norm he₁_norm hpoly.2.1
  have hB03_frob : bivectorFrobSq4 (wedgeBivector4 w₀ e₂) ≤ (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 :=
    wedge_frob_bound_helper hA_w0 hw₀_norm he₂_norm hpoly.2.1
  have hB23_frob : bivectorFrobSq4 (wedgeBivector4 e₁ e₂) ≤ (12 * M ^ 2 * (1 + q) ^ 2) ^ 2 :=
    wedge_frob_bound_helper hA_e he₁_norm he₂_norm hpoly.2.2.1
  have hB12_frob : bivectorFrobSq4 (wedgeBivector4 ξ e₁) ≤ (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 :=
    wedge_frob_bound_helper hA_xi hξ_norm he₁_norm hpoly.2.2.2
  have hB13_frob : bivectorFrobSq4 (wedgeBivector4 ξ e₂) ≤ (7 * M ^ 2 * (1 + q) ^ 2) ^ 2 :=
    wedge_frob_bound_helper hA_xi hξ_norm he₂_norm hpoly.2.2.2
  -- Expand the total contraction into principal + 6 remainder pairings
  have hexpand := sum4_linear_decomp8 ((1 + q)⁻¹ ^ 4)
    (fun a b c d => Ŵ₂ a b * Ŵ₂ c d - Ŵ₁ a b * Ŵ₁ c d) R_mat
    R₀₁₀₁ R₀₂₀₂ R₀₃₀₃ (-R₁₃₁₃) R₁₃₁₃ R₂₃₂₃ R₀₂₁₂ R₀₃₁₃
    (fun a b c d => wedgeBivector4 w₀ ξ a b * wedgeBivector4 w₀ ξ c d)
    (fun a b c d => wedgeBivector4 w₀ e₁ a b * wedgeBivector4 w₀ e₁ c d)
    (fun a b c d => wedgeBivector4 w₀ e₂ a b * wedgeBivector4 w₀ e₂ c d)
    (fun a b c d => wedgeBivector4 ξ e₁ a b * wedgeBivector4 ξ e₁ c d)
    (fun a b c d => wedgeBivector4 ξ e₂ a b * wedgeBivector4 ξ e₂ c d)
    (fun a b c d => wedgeBivector4 e₁ e₂ a b * wedgeBivector4 e₁ e₂ c d)
    (fun a b c d => wedgeBivector4 w₀ e₁ a b * wedgeBivector4 ξ e₁ c d +
                    wedgeBivector4 ξ e₁ a b * wedgeBivector4 w₀ e₁ c d)
    (fun a b c d => wedgeBivector4 w₀ e₂ a b * wedgeBivector4 ξ e₂ c d +
                    wedgeBivector4 ξ e₂ a b * wedgeBivector4 w₀ e₂ c d)
    hR_decomp
  rw [sum4_bivector_pair, sum4_bivector_pair, sum4_bivector_pair,
      sum4_bivector_pair, sum4_bivector_pair, sum4_bivector_pair,
      sum4_bivector_sym_pair, sum4_bivector_sym_pair] at hexpand
  have hprin_lo : 30 * (ξ 0) ^ 2 * R₁₃₁₃ ≤
      (-R₁₃₁₃) * (bivectorInner4 Ŵ₂ (wedgeBivector4 ξ e₁) * bivectorInner4 Ŵ₂ (wedgeBivector4 ξ e₁) -
                  bivectorInner4 Ŵ₁ (wedgeBivector4 ξ e₁) * bivectorInner4 Ŵ₁ (wedgeBivector4 ξ e₁)) +
      R₁₃₁₃ * (bivectorInner4 Ŵ₂ (wedgeBivector4 ξ e₂) * bivectorInner4 Ŵ₂ (wedgeBivector4 ξ e₂) -
               bivectorInner4 Ŵ₁ (wedgeBivector4 ξ e₂) * bivectorInner4 Ŵ₁ (wedgeBivector4 ξ e₂)) := by
    rw [hB₁₂_I₁, hB₁₃_I₂, hB₁₂_I₂, hB₁₃_I₁]
    have hbiv_pr : 30 ≤ bivectorFrobSq4 Ŵ₁ ^ 2 + bivectorFrobSq4 Ŵ₂ ^ 2 -
        2 * (bivectorInner4 Ŵ₁ Ŵ₂) ^ 2 := hbiv.2.2.2.2.2
    have hrew :
        (-R₁₃₁₃) * ((-(ξ 0) * bivectorInner4 Ŵ₁ Ŵ₂) * (-(ξ 0) * bivectorInner4 Ŵ₁ Ŵ₂) -
                    (-(ξ 0) * bivectorFrobSq4 Ŵ₁) * (-(ξ 0) * bivectorFrobSq4 Ŵ₁)) +
        R₁₃₁₃ * ((-(ξ 0) * bivectorFrobSq4 Ŵ₂) * (-(ξ 0) * bivectorFrobSq4 Ŵ₂) -
                 (-(ξ 0) * bivectorInner4 Ŵ₁ Ŵ₂) * (-(ξ 0) * bivectorInner4 Ŵ₁ Ŵ₂)) =
        R₁₃₁₃ * ((ξ 0) ^ 2 * (bivectorFrobSq4 Ŵ₁ ^ 2 + bivectorFrobSq4 Ŵ₂ ^ 2 -
          2 * (bivectorInner4 Ŵ₁ Ŵ₂) ^ 2)) := by ring
    rw [hrew]
    have h1 : 30 * (ξ 0) ^ 2 ≤ (ξ 0) ^ 2 * (bivectorFrobSq4 Ŵ₁ ^ 2 + bivectorFrobSq4 Ŵ₂ ^ 2 -
        2 * (bivectorInner4 Ŵ₁ Ŵ₂) ^ 2) :=
      calc 30 * (ξ 0) ^ 2 = (ξ 0) ^ 2 * 30 := by ring
        _ ≤ (ξ 0) ^ 2 * (bivectorFrobSq4 Ŵ₁ ^ 2 + bivectorFrobSq4 Ŵ₂ ^ 2 -
              2 * (bivectorInner4 Ŵ₁ Ŵ₂) ^ 2) :=
            mul_le_mul_of_nonneg_left hbiv_pr (sq_nonneg _)
    calc 30 * (ξ 0) ^ 2 * R₁₃₁₃ = R₁₃₁₃ * (30 * (ξ 0) ^ 2) := by ring
      _ ≤ R₁₃₁₃ * ((ξ 0) ^ 2 * (bivectorFrobSq4 Ŵ₁ ^ 2 + bivectorFrobSq4 Ŵ₂ ^ 2 -
            2 * (bivectorInner4 Ŵ₁ Ŵ₂) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hR_nn
  have hK5 : 0 ≤ 5 * M ^ 2 * (1 + q) ^ 2 := by positivity
  have hK7 : 0 ≤ 7 * M ^ 2 * (1 + q) ^ 2 := by positivity
  have hK12 : 0 ≤ 12 * M ^ 2 * (1 + q) ^ 2 := by positivity
  have hr1' := rem_term_lower M q R₀₁₀₁ _ 5 hM_nn hq_nn (by norm_num)
    (hD_bound (wedgeBivector4 w₀ ξ) (wedgeBivector4 w₀ ξ) _ _ hK5 hK5 hB01_frob hB01_frob)
  have hr2' := rem_term_lower M q R₀₂₀₂ _ 7 hM_nn hq_nn (by norm_num)
    (hD_bound (wedgeBivector4 w₀ e₁) (wedgeBivector4 w₀ e₁) _ _ hK7 hK7 hB02_frob hB02_frob)
  have hr3' := rem_term_lower M q R₀₃₀₃ _ 7 hM_nn hq_nn (by norm_num)
    (hD_bound (wedgeBivector4 w₀ e₂) (wedgeBivector4 w₀ e₂) _ _ hK7 hK7 hB03_frob hB03_frob)
  have hr4' := rem_term_lower M q R₂₃₂₃ _ 12 hM_nn hq_nn (by norm_num)
    (hD_bound (wedgeBivector4 e₁ e₂) (wedgeBivector4 e₁ e₂) _ _ hK12 hK12 hB23_frob hB23_frob)
  have hr5' := rem_term_lower2 M q R₀₂₁₂ _ 7 hM_nn hq_nn (by norm_num)
    (hD_bound (wedgeBivector4 w₀ e₁) (wedgeBivector4 ξ e₁) _ _ hK7 hK7 hB02_frob hB12_frob)
  have hr6' := rem_term_lower2 M q R₀₃₁₃ _ 7 hM_nn hq_nn (by norm_num)
    (hD_bound (wedgeBivector4 w₀ e₂) (wedgeBivector4 ξ e₂) _ _ hK7 hK7 hB03_frob hB13_frob)
  have hcomb := combine_7_lower (ξ 0) q M R₁₃₁₃ R₀₁₀₁ R₀₂₀₂ R₀₃₀₃ R₂₃₂₃ R₀₂₁₂ R₀₃₁₃
    _ _ _ _ _ _ _ _ hq_nn hprin_lo hr1' hr2' hr3' hr4' hr5' hr6'
  exact le_trans (show _ ≤ _ from hcomb) (le_of_eq hexpand.symm)

end TruthMines.StrongCosmicCensorship
