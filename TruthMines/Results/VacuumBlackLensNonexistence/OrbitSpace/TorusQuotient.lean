module

public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.TimelikeSpan
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus quotient local orbit types, simple connectedness, and finite rod decomposition (§4)

Formalizes the algebraic, Lie-theoretic, topological, and combinatorial pillars of §4 of the
manifold-to-Weyl bridge `B1`, targeting `TruthMines.Results.WeylBlackLens.Statement.Boundary`
and `Exterior`:

1. §4.1 Local slice isotropy:
   - `so3_centralizer_of_quarter_turn`: centralizer of `SO(2)` in `SO(3)` preserves the axis.
   - `so3_exists_unit_fixed_vec`, `so3_commuting_order_three`, `no_injective_zmod3_sq_in_so3`,
     `no_injective_torus_in_so3`: no faithful `T²`-action embeds in `SO(3)`, ruling out full
     `T²` fixed points on the 3D horizon `H`.
   - `so2_fix_unit_vec_eq_one`: orientation-preserving orthogonal transformations of `ℝ²`
     preserving the inward normal are trivial, ruling out finite stabilizers on the horizon
     interior.
   - `torus_weight_bijective_iff_index_one`, `primitive_of_index_one`: unimodularity
     `VacuumLens.index u v = 1` and primitivity at torus fixed points (corners).
2. §4.2 Simple connectedness of `N₄` and the 2D orbit quotient `B`:
   - `fundamentalGroup_subsingleton_of_retraction`: `π₁(E) = 1` descends to any retract `Σ`.
   - `fundamentalGroup_subsingleton_of_connected_fiber_quotient`: if `q : X → B` is a continuous
     surjection with path-connected fibers and local continuous sections, then `π₁(X) = 1`
     implies `π₁(B) = 1` (by uniform interval subdivision and fiber-connected path lifting).
3. §4.3 Absence of finite exceptional stabilizers:
   - `hom_eq_one_of_normalClosure_eq_top`, `no_finite_exceptional_stabilizer`: normal-generation
     winding-number obstruction excluding interior `ℤ/mℤ` (`m > 1`) stabilizers.
4. §4.4 Horizon quotient interval and finite rod decomposition bridge:
   - `unitCircle_punctured_homeomorph_real`,
     `connected_compact_proper_subset_of_unitCircle_is_interval`: a connected compact horizon
     subset of `∂B \ ∂_∞ B` is a closed interval `[a, b]`, not `S¹`.
   - `normalizePrimitive`, `RodChainSpec`, `RodChainSpec.toChain`, and
     `RodChainSpec.axialEnd_lattice`: constructs `WeylBlackLens.Chain` and proves the
     `start`, `last`, `bounds`, `far`, `primitive`, and `basis` invariants of
     `WeylBlackLens.AxialEnd`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Matrix
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

namespace TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace

noncomputable section

/-! ## 1. Local slice isotropy: `SO(3)`, `SO(2)`, and unimodular torus corners (§4.1) -/

section LocalSliceIsotropy

/-- Special orthogonal predicate `A ∈ SO(3)` on real `3×3` matrices. -/
def IsSO3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Aᵀ * A = 1 ∧ A.det = 1

theorem isSO3_one : IsSO3 (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨by simp, Matrix.det_one⟩

theorem isSO3_mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) (hB : IsSO3 B) :
    IsSO3 (A * B) := by
  refine ⟨?_, by rw [Matrix.det_mul, hA.2, hB.2, one_mul]⟩
  calc (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = Bᵀ * 1 * B := by rw [hA.1]
    _ = 1 := by rw [Matrix.mul_one, hB.1]

theorem isSO3_mul_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) :
    A * Aᵀ = 1 :=
  mul_eq_one_comm.mp hA.1

theorem isSO3_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) :
    IsSO3 Aᵀ :=
  ⟨by rw [Matrix.transpose_transpose]; exact isSO3_mul_transpose hA,
   by rw [Matrix.det_transpose]; exact hA.2⟩

/-- Any `A ∈ SO(3)` commuting with the quarter-turn `J` in the `(0, 1)`-plane fixes the
`e₂`-axis and acts as a rotation in the `(0, 1)`-plane. -/
theorem so3_centralizer_of_quarter_turn {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A)
    (hComm : A * !![0, -1, 0; 1, 0, 0; 0, 0, 1] = !![0, -1, 0; 1, 0, 0; 0, 0, 1] * A) :
    A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧
    A 0 0 = A 1 1 ∧ A 1 0 = -A 0 1 ∧ A 2 2 = 1 ∧ A 0 0 ^ 2 + A 0 1 ^ 2 = 1 := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  have hEntry : ∀ i j : Fin 3, (A * J) i j = (J * A) i j := fun i j =>
    congrFun (congrFun hComm i) j
  have h00 := hEntry 0 0
  have h01 := hEntry 0 1
  have h02 := hEntry 0 2
  have h12 := hEntry 1 2
  have h20 := hEntry 2 0
  have h21 := hEntry 2 1
  simp only [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul,
    zero_add, add_zero] at h00 h01 h02 h12 h20 h21
  have hA02 : A 0 2 = 0 := by linarith
  have hA12 : A 1 2 = 0 := by linarith
  have hA20 : A 2 0 = 0 := by linarith
  have hA21 : A 2 1 = 0 := by linarith
  have hA00 : A 0 0 = A 1 1 := by linarith
  have hA10 : A 1 0 = -A 0 1 := by linarith
  have horth00 : (Aᵀ * A) 0 0 = 1 := congrFun (congrFun hA.1 0) 0
  have horth22 : (Aᵀ * A) 2 2 = 1 := congrFun (congrFun hA.1 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at horth00 horth22
  have hnorm01 : A 0 0 ^ 2 + A 0 1 ^ 2 = 1 := by
    rw [hA10, hA20] at horth00; nlinarith
  have hdet := hA.2
  rw [Matrix.det_fin_three, ← hA00, hA10, hA02, hA12, hA20, hA21] at hdet
  have hA22 : A 2 2 = 1 := by nlinarith
  exact ⟨hA02, hA12, hA20, hA21, hA00, hA10, hA22, hnorm01⟩

/-- Every element of `SO(3)` fixes a unit vector (`det(A - 1) = 0`). -/
theorem so3_exists_unit_fixed_vec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) :
    ∃ e : Fin 3 → ℝ, e ⬝ᵥ e = 1 ∧ A *ᵥ e = e := by
  have hdet0 : (A - 1).det = 0 := by
    have hfac : A - 1 = A * (1 - Aᵀ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, isSO3_mul_transpose hA]
    have hneg : (A - 1).det = -(A - 1).det := by
      calc (A - 1).det = (A * (1 - Aᵀ)).det := by rw [hfac]
        _ = A.det * (1 - Aᵀ).det := Matrix.det_mul _ _
        _ = (1 - Aᵀ).det := by rw [hA.2, one_mul]
        _ = ((1 - A)ᵀ).det := by rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (1 - A).det := Matrix.det_transpose _
        _ = (-(A - 1)).det := by congr 1; abel
        _ = (-1 : ℝ) ^ Fintype.card (Fin 3) * (A - 1).det := Matrix.det_neg _
        _ = -(A - 1).det := by norm_num
    linarith
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAv : A *ᵥ v = v := by
    have h1 : A *ᵥ v - v = 0 := by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv0
    exact sub_eq_zero.mp h1
  have hvpos : 0 < v ⬝ᵥ v := by
    have hnn : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    refine lt_of_le_of_ne hnn fun heq => hvne ?_
    have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using heq.symm
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i; fin_cases i <;> simp [h0, h1, h2]
  let r : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hvpos
  let e : Fin 3 → ℝ := r⁻¹ • v
  refine ⟨e, ?_, ?_⟩
  · simp only [e, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : r * r = v ⬝ᵥ v := Real.mul_self_sqrt hvpos.le
    have hrne : r ≠ 0 := hrpos.ne'
    calc r⁻¹ * (r⁻¹ * (v ⬝ᵥ v)) = r⁻¹ * (r⁻¹ * (r * r)) := by rw [hsq]
      _ = 1 := by field_simp [hrne]
  · simp only [e, Matrix.mulVec_smul, hAv]

/-- Any unit vector `e ∈ ℝ³` extends to a positively oriented orthonormal basis `Q ∈ SO(3)`
whose third column is `e`. -/
theorem exists_so3_basis_with_last {e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, IsSO3 Q ∧ Q *ᵥ ![0, 0, 1] = e := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have h := he
    simp only [dotProduct, Fin.sum_univ_three] at h
    linarith
  have hex_u1 : ∃ u1 : Fin 3 → ℝ, u1 ⬝ᵥ u1 = 1 ∧ e ⬝ᵥ u1 = 0 := by
    by_cases h0 : e 0 ^ 2 < 1
    · have hpos : 0 < 1 - e 0 ^ 2 := by linarith
      let s : ℝ := Real.sqrt (1 - e 0 ^ 2)
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      have hssq : s ^ 2 = 1 - e 0 ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨s⁻¹ • ![1 - e 0 ^ 2, -(e 0 * e 1), -(e 0 * e 2)], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have hsne : s ≠ 0 := hspos.ne'
        have hnum : (1 - e 0 ^ 2) ^ 2 + (-(e 0 * e 1)) ^ 2 + (-(e 0 * e 2)) ^ 2 =
            1 - e 0 ^ 2 := by nlinarith
        calc s⁻¹ * (1 - e 0 ^ 2) * (s⁻¹ * (1 - e 0 ^ 2)) +
             s⁻¹ * -(e 0 * e 1) * (s⁻¹ * -(e 0 * e 1)) +
             s⁻¹ * -(e 0 * e 2) * (s⁻¹ * -(e 0 * e 2))
            = (s ^ 2)⁻¹ * ((1 - e 0 ^ 2) ^ 2 + (-(e 0 * e 1)) ^ 2 + (-(e 0 * e 2)) ^ 2) := by
              ring
          _ = (1 - e 0 ^ 2)⁻¹ * (1 - e 0 ^ 2) := by rw [hssq, hnum]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        calc e 0 * (s⁻¹ * (1 - e 0 ^ 2)) + e 1 * (s⁻¹ * -(e 0 * e 1)) +
              e 2 * (s⁻¹ * -(e 0 * e 2))
            = s⁻¹ * e 0 * (1 - (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2)) := by ring
          _ = 0 := by rw [he_sq]; ring
    · have h1 : e 1 ^ 2 < 1 := by nlinarith
      have hpos : 0 < 1 - e 1 ^ 2 := by linarith
      let s : ℝ := Real.sqrt (1 - e 1 ^ 2)
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      have hssq : s ^ 2 = 1 - e 1 ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨s⁻¹ • ![-(e 1 * e 0), 1 - e 1 ^ 2, -(e 1 * e 2)], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have hnum : (-(e 1 * e 0)) ^ 2 + (1 - e 1 ^ 2) ^ 2 + (-(e 1 * e 2)) ^ 2 =
            1 - e 1 ^ 2 := by nlinarith
        calc s⁻¹ * -(e 1 * e 0) * (s⁻¹ * -(e 1 * e 0)) +
             s⁻¹ * (1 - e 1 ^ 2) * (s⁻¹ * (1 - e 1 ^ 2)) +
             s⁻¹ * -(e 1 * e 2) * (s⁻¹ * -(e 1 * e 2))
            = (s ^ 2)⁻¹ * ((-(e 1 * e 0)) ^ 2 + (1 - e 1 ^ 2) ^ 2 + (-(e 1 * e 2)) ^ 2) := by
              ring
          _ = (1 - e 1 ^ 2)⁻¹ * (1 - e 1 ^ 2) := by rw [hssq, hnum]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        calc e 0 * (s⁻¹ * -(e 1 * e 0)) + e 1 * (s⁻¹ * (1 - e 1 ^ 2)) +
              e 2 * (s⁻¹ * -(e 1 * e 2))
            = s⁻¹ * e 1 * (1 - (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2)) := by ring
          _ = 0 := by rw [he_sq]; ring
  obtain ⟨u1, hu1_norm, he_u1⟩ := hex_u1
  have hu1_sq : u1 0 ^ 2 + u1 1 ^ 2 + u1 2 ^ 2 = 1 := by
    have h := hu1_norm; simp only [dotProduct, Fin.sum_univ_three] at h; linarith
  have heu1_0 : e 0 * u1 0 + e 1 * u1 1 + e 2 * u1 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using he_u1
  let u2 : Fin 3 → ℝ :=
    ![e 1 * u1 2 - e 2 * u1 1, e 2 * u1 0 - e 0 * u1 2, e 0 * u1 1 - e 1 * u1 0]
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j =>
      match j with
      | ⟨0, _⟩ => u1 i
      | ⟨1, _⟩ => u2 i
      | ⟨2, _⟩ => e i
  have hu2_sq : u2 0 ^ 2 + u2 1 ^ 2 + u2 2 ^ 2 = 1 := by
    have hlag : (e 1 * u1 2 - e 2 * u1 1) ^ 2 + (e 2 * u1 0 - e 0 * u1 2) ^ 2 +
        (e 0 * u1 1 - e 1 * u1 0) ^ 2 =
        (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) * (u1 0 ^ 2 + u1 1 ^ 2 + u1 2 ^ 2) -
        (e 0 * u1 0 + e 1 * u1 1 + e 2 * u1 2) ^ 2 := by ring
    simp only [u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hlag, he_sq, hu1_sq, heu1_0]; ring
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Q, Matrix.of_apply,
        u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.one_apply] <;>
      (try norm_num) <;>
      nlinarith
  · rw [Matrix.det_fin_three]
    simp only [Q, Matrix.of_apply, u2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hdet_id :
        u1 0 * ((e 2 * u1 0 - e 0 * u1 2) * e 2 - (e 0 * u1 1 - e 1 * u1 0) * e 1) -
        (e 1 * u1 2 - e 2 * u1 1) * (u1 1 * e 2 - u1 2 * e 1) +
        e 0 * (u1 1 * (e 0 * u1 1 - e 1 * u1 0) - u1 2 * (e 2 * u1 0 - e 0 * u1 2)) =
        (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) * (u1 0 ^ 2 + u1 1 ^ 2 + u1 2 ^ 2) -
        (e 0 * u1 0 + e 1 * u1 1 + e 2 * u1 2) ^ 2 := by ring
    nlinarith
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Q, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, mul_one, zero_add]

/-- Any `A ∈ SO(3)` fixing `![0, 0, 1]` is a planar rotation `!![a, -b, 0; b, a, 0; 0, 0, 1]`. -/
private theorem so3_fix_e2_form {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A)
    (hfix : A *ᵥ ![0, 0, 1] = ![0, 0, 1]) :
    A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 2 = 1 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧
    A 0 0 = A 1 1 ∧ A 1 0 = -A 0 1 ∧ A 0 0 ^ 2 + A 0 1 ^ 2 = 1 := by
  have hc0 : A 0 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix 0
  have hc1 : A 1 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix 1
  have hc2 : A 2 2 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hfix 2
  have hAAt := isSO3_mul_transpose hA
  have hr22 : (A * Aᵀ) 2 2 = 1 := congrFun (congrFun hAAt 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hc2] at hr22
  have hr20 : A 2 0 = 0 := by nlinarith
  have hr21 : A 2 1 = 0 := by nlinarith
  have h00 : (Aᵀ * A) 0 0 = 1 := congrFun (congrFun hA.1 0) 0
  have h11 : (Aᵀ * A) 1 1 = 1 := congrFun (congrFun hA.1 1) 1
  have h01 : (Aᵀ * A) 0 1 = 0 := congrFun (congrFun hA.1 0) 1
  have hR00 : (A * Aᵀ) 0 0 = 1 := congrFun (congrFun hAAt 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    hc0, hr20, hr21] at h00 h11 h01 hR00
  have h01' : A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 := by
    simpa [Matrix.one_apply] using h01
  have hdet := hA.2
  rw [Matrix.det_fin_three] at hdet
  rw [hc0, hc1, hc2, hr20, hr21] at hdet
  have hdet2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by linarith
  have hsq1 : (A 0 0 - A 1 1) ^ 2 + (A 1 0 + A 0 1) ^ 2 = 0 := by nlinarith
  have ha : A 0 0 = A 1 1 := by nlinarith
  have hb : A 1 0 = -A 0 1 := by nlinarith
  have hnorm : A 0 0 ^ 2 + A 0 1 ^ 2 = 1 := by nlinarith
  exact ⟨hc0, hc1, hc2, hr20, hr21, ha, hb, hnorm⟩

/-- §4.1 Rank-1 obstruction in `SO(3)`:
if `A, B ∈ SO(3)` commute, satisfy `A³ = 1`, `B³ = 1`, and `A ≠ 1`, then `B ∈ {1, A, A²}`. -/
theorem so3_commuting_order_three {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsSO3 A) (hB : IsSO3 B) (hComm : A * B = B * A)
    (hA3 : A * A * A = 1) (hB3 : B * B * B = 1) (hAne : A ≠ 1) :
    B = 1 ∨ B = A ∨ B = A * A := by
  obtain ⟨e, he, hAe⟩ := so3_exists_unit_fixed_vec hA
  obtain ⟨Q, hQ, hQe⟩ := exists_so3_basis_with_last he
  have hQt := isSO3_transpose hQ
  have hQQ : Q * Qᵀ = 1 := isSO3_mul_transpose hQ
  let A' : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * A * Q
  let B' : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * B * Q
  have hA' : IsSO3 A' := isSO3_mul (isSO3_mul hQt hA) hQ
  have hB' : IsSO3 B' := isSO3_mul (isSO3_mul hQt hB) hQ
  have hA'B' : A' * B' = B' * A' := by
    simp only [A', B', Matrix.mul_assoc]
    have h1 : Q * (Qᵀ * (B * Q)) = B * Q := by
      rw [← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]
    have h2 : Q * (Qᵀ * (A * Q)) = A * Q := by
      rw [← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]
    rw [h1, h2, ← Matrix.mul_assoc A B, hComm, Matrix.mul_assoc]
  have hA'3 : A' * A' * A' = 1 := by
    have hmul2 : A' * A' = Qᵀ * (A * A) * Q := by
      simp only [A', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]
    rw [hmul2]
    calc Qᵀ * (A * A) * Q * (Qᵀ * A * Q)
        = Qᵀ * (A * A) * (Q * Qᵀ) * A * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * (A * A * A) * Q := by rw [hQQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hA3, Matrix.mul_one, hQ.1]
  have hB'3 : B' * B' * B' = 1 := by
    have hmul2 : B' * B' = Qᵀ * (B * B) * Q := by
      simp only [B', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]
    rw [hmul2]
    calc Qᵀ * (B * B) * Q * (Qᵀ * B * Q)
        = Qᵀ * (B * B) * (Q * Qᵀ) * B * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * (B * B * B) * Q := by rw [hQQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hB3, Matrix.mul_one, hQ.1]
  have hconj : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * X * Q = Qᵀ * Y * Q → X = Y := by
    intro X Y hXY
    have hL : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, Q * (Qᵀ * Z * Q) * Qᵀ = Z := fun Z => by
      calc Q * (Qᵀ * Z * Q) * Qᵀ = (Q * Qᵀ) * Z * (Q * Qᵀ) := by simp [Matrix.mul_assoc]
        _ = Z := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    rw [← hL X, hXY, hL Y]
  have hA'ne : A' ≠ 1 := by
    intro h1
    apply hAne
    apply hconj
    simpa [A', Matrix.mul_one, hQ.1] using h1
  have hA'fix : A' *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    change (Qᵀ * A * Q) *ᵥ ![0, 0, 1] = ![0, 0, 1]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQe, hAe,
        ← hQe, Matrix.mulVec_mulVec, hQ.1, Matrix.one_mulVec]
  obtain ⟨ha02, ha12, ha22, ha20, ha21, ha00, ha10, hanorm⟩ := so3_fix_e2_form hA' hA'fix
  let a : ℝ := A' 0 0
  let b : ℝ := A' 0 1
  have hA'eq : A' = !![a, b, 0; -b, a, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, ha02, ha12, ha22, ha20, ha21, ha00, ha10]
  have hA'3_00 : (A' * A' * A') 0 0 = 1 := congrFun (congrFun hA'3 0) 0
  have hA'3_01 : (A' * A' * A') 0 1 = 0 := congrFun (congrFun hA'3 0) 1
  rw [hA'eq] at hA'3_00 hA'3_01
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA'3_00 hA'3_01
  have hbne : b ≠ 0 := by
    intro hb0
    have ha1 : a = 1 := by nlinarith
    apply hA'ne
    rw [hA'eq, ha1, hb0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpoly0 : a * (a ^ 2 - 3 * b ^ 2) = 1 := by linarith [hA'3_00]
  have hpoly1 : b * (3 * a ^ 2 - b ^ 2) = 0 := by linarith [hA'3_01]
  have h3a2 : 3 * a ^ 2 - b ^ 2 = 0 := (mul_eq_zero.mp hpoly1).resolve_left hbne
  have ha_sq : a ^ 2 = 1 / 4 := by linarith [hanorm, h3a2]
  have hb_sq : b ^ 2 = 3 / 4 := by linarith [hanorm, ha_sq]
  have ha_val : a = -1 / 2 := by nlinarith only [hpoly0, ha_sq, hb_sq]
  -- Commutation forces `B'` to preserve `![0, 0, 1]` up to sign, and `B'³ = 1` fixes `+1`.
  have hC02 : (A' * B') 0 2 = (B' * A') 0 2 := congrFun (congrFun hA'B' 0) 2
  have hC12 : (A' * B') 1 2 = (B' * A') 1 2 := congrFun (congrFun hA'B' 1) 2
  rw [hA'eq] at hC02 hC12
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hC02 hC12
  rw [ha_val] at hC02 hC12
  have hC02' : (-3 / 2 : ℝ) * B' 0 2 + b * B' 1 2 = 0 := by linarith
  have hC12' : -b * B' 0 2 + (-3 / 2 : ℝ) * B' 1 2 = 0 := by linarith
  have hb02 : B' 0 2 = 0 := by
    have hcomb : ((9 / 4 : ℝ) + b ^ 2) * B' 0 2 = 0 := by
      have e1 : (-3 / 2 : ℝ) * ((-3 / 2 : ℝ) * B' 0 2 + b * B' 1 2) = 0 := by rw [hC02']; ring
      have e2 : (-b) * (-b * B' 0 2 + (-3 / 2 : ℝ) * B' 1 2) = 0 := by rw [hC12']; ring
      linarith
    rw [hb_sq] at hcomb
    linarith
  have hb12 : B' 1 2 = 0 := by
    rw [hb02] at hC12'
    linarith
  have hB'22_sq : (B'ᵀ * B') 2 2 = 1 := congrFun (congrFun hB'.1 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hb02, hb12] at hB'22_sq
  have hB'22_sq' : B' 2 2 ^ 2 = 1 := by nlinarith only [hB'22_sq]
  have h22' : (B' * B'ᵀ) 2 2 = 1 := congrFun (congrFun (isSO3_mul_transpose hB') 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h22'
  have hB'20 : B' 2 0 = 0 := by
    nlinarith only [h22', hB'22_sq', sq_nonneg (B' 2 0), sq_nonneg (B' 2 1)]
  have hB'21 : B' 2 1 = 0 := by
    nlinarith only [h22', hB'22_sq', sq_nonneg (B' 2 0), sq_nonneg (B' 2 1)]
  have hB'22_cube : (B' * B' * B') 2 2 = 1 := congrFun (congrFun hB'3 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hb02, hb12, hB'20, hB'21] at hB'22_cube
  have hb22 : B' 2 2 = 1 := by nlinarith only [hB'22_sq', hB'22_cube]
  have hB'fix : B' *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb02, hb12, hb22]
  obtain ⟨_, _, _, _, _, hb00, hb10, hbnorm⟩ := so3_fix_e2_form hB' hB'fix
  let c : ℝ := B' 0 0
  let d : ℝ := B' 0 1
  have hB'eq : B' = !![c, d, 0; -d, c, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c, d, hb02, hb12, hb22, hB'20, hB'21, hb00, hb10]
  have hB'3_00 : (B' * B' * B') 0 0 = 1 := congrFun (congrFun hB'3 0) 0
  have hB'3_01 : (B' * B' * B') 0 1 = 0 := congrFun (congrFun hB'3 0) 1
  rw [hB'eq] at hB'3_00 hB'3_01
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hB'3_00 hB'3_01
  have hB'_cases : B' = 1 ∨ B' = A' ∨ B' = A' * A' := by
    have hBp0 : c * (c ^ 2 - 3 * d ^ 2) = 1 := by linarith [hB'3_00]
    have hBp1 : d * (3 * c ^ 2 - d ^ 2) = 0 := by linarith [hB'3_01]
    by_cases hd0 : d = 0
    · left
      have hc1 : c = 1 := by nlinarith only [hBp0, hbnorm, hd0]
      rw [hB'eq, hc1, hd0]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · right
      have h3c2 : 3 * c ^ 2 - d ^ 2 = 0 := (mul_eq_zero.mp hBp1).resolve_left hd0
      have hc_sq : c ^ 2 = 1 / 4 := by linarith [hbnorm, h3c2]
      have hd_sq : d ^ 2 = 3 / 4 := by linarith [hbnorm, hc_sq]
      have hc_val : c = -1 / 2 := by nlinarith only [hBp0, hc_sq, hd_sq]
      have hdb : d = b ∨ d = -b := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      rcases hdb with hdb1 | hdb2
      · left
        rw [hB'eq, hA'eq, hc_val, ha_val, hdb1]
      · right
        rw [hB'eq, hA'eq, hdb2]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, ha_val, hc_val] <;> nlinarith only [hb_sq]
  rcases hB'_cases with h1 | h2 | h3
  · left
    apply hconj; simpa [B', Matrix.mul_one, hQ.1] using h1
  · right; left
    exact hconj B A h2
  · right; right
    apply hconj
    calc Qᵀ * B * Q = A' * A' := h3
      _ = Qᵀ * (A * A) * Q := by
        simp only [A', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]

/-- §4.1 No injective representation of `ℤ/3ℤ × ℤ/3ℤ` exists in `SO(3)`. -/
theorem no_injective_zmod3_sq_in_so3 (f : ZMod 3 × ZMod 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hSO3 : ∀ x, IsSO3 (f x)) (h0 : f 0 = 1) (hadd : ∀ x y, f (x + y) = f x * f y) :
    ¬ Function.Injective f := by
  intro hinj
  let A := f (1, 0)
  let B := f (0, 1)
  have hComm : A * B = B * A := by
    rw [← hadd, ← hadd, add_comm]
  have hA3 : A * A * A = 1 := by
    rw [← hadd, ← hadd]
    have hsum : ((1 : ZMod 3), (0 : ZMod 3)) + (1, 0) + (1, 0) = 0 := by decide
    rw [hsum, h0]
  have hB3 : B * B * B = 1 := by
    rw [← hadd, ← hadd]
    have hsum : ((0 : ZMod 3), (1 : ZMod 3)) + (0, 1) + (0, 1) = 0 := by decide
    rw [hsum, h0]
  have hAne : A ≠ 1 := by
    intro h1
    have := hinj (h1.trans h0.symm)
    exact absurd this (by decide)
  rcases so3_commuting_order_three (hSO3 _) (hSO3 _) hComm hA3 hB3 hAne with h1 | h2 | h3
  · exact absurd (hinj (h1.trans h0.symm)) (by decide)
  · exact absurd (hinj h2) (by decide)
  · have hA2 : A * A = f (2, 0) := by
      rw [← hadd]
      have hsum : ((1 : ZMod 3), (0 : ZMod 3)) + (1, 0) = (2, 0) := by decide
      rw [hsum]
    exact absurd (hinj (h3.trans hA2)) (by decide)

/-- §4.1 Exclusion of full `T²` fixed points on the 3D horizon `H`:
no `ℤ²`-periodic homomorphism `ρ : ℝ² → SO(3)` can have kernel equal to `ℤ²`
(i.e. no faithful representation of `T² = ℝ² / ℤ²` embeds in `SO(3)`). -/
theorem no_injective_torus_in_so3 (ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hSO3 : ∀ x, IsSO3 (ρ x)) (h0 : ρ (0, 0) = 1)
    (hadd : ∀ x y, ρ (x + y) = ρ x * ρ y)
    (hper : ∀ x : ℝ × ℝ, ∀ m n : ℤ, ρ (x.1 + m, x.2 + n) = ρ x) :
    ∃ x : ℝ × ℝ, ρ x = 1 ∧ ¬ (∃ m n : ℤ, x.1 = m ∧ x.2 = n) := by
  by_contra hall
  push Not at hall
  let lift : ZMod 3 → ℝ := fun z =>
    match z with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1 / 3
    | ⟨2, _⟩ => 2 / 3
  let f : ZMod 3 × ZMod 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p => ρ (lift p.1, lift p.2)
  have hf_so3 : ∀ p, IsSO3 (f p) := fun p => hSO3 _
  have hf_0 : f 0 = 1 := h0
  have hf_add : ∀ p q, f (p + q) = f p * f q := by
    intro p q
    rw [← hadd]
    have hmod : ∀ a b : ZMod 3,
        ∃ k : ℤ, lift a + lift b = lift (a + b) + (k : ℝ) := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact ⟨0, by change (0 : ℝ) + 0 = 0 + (0 : ℤ); norm_num⟩
      · exact ⟨0, by change (0 : ℝ) + 1 / 3 = 1 / 3 + (0 : ℤ); norm_num⟩
      · exact ⟨0, by change (0 : ℝ) + 2 / 3 = 2 / 3 + (0 : ℤ); norm_num⟩
      · exact ⟨0, by change (1 / 3 : ℝ) + 0 = 1 / 3 + (0 : ℤ); norm_num⟩
      · exact ⟨0, by change (1 / 3 : ℝ) + 1 / 3 = 2 / 3 + (0 : ℤ); norm_num⟩
      · exact ⟨1, by change (1 / 3 : ℝ) + 2 / 3 = 0 + (1 : ℤ); norm_num⟩
      · exact ⟨0, by change (2 / 3 : ℝ) + 0 = 2 / 3 + (0 : ℤ); norm_num⟩
      · exact ⟨1, by change (2 / 3 : ℝ) + 1 / 3 = 0 + (1 : ℤ); norm_num⟩
      · exact ⟨1, by change (2 / 3 : ℝ) + 2 / 3 = 1 / 3 + (1 : ℤ); norm_num⟩
    obtain ⟨k1, hk1⟩ := hmod p.1 q.1
    obtain ⟨k2, hk2⟩ := hmod p.2 q.2
    have hpair : (lift p.1, lift p.2) + (lift q.1, lift q.2) =
        (lift (p.1 + q.1) + k1, lift (p.2 + q.2) + k2) := Prod.ext hk1 hk2
    change ρ (lift (p.1 + q.1), lift (p.2 + q.2)) = ρ ((lift p.1, lift p.2) + (lift q.1, lift q.2))
    rw [hpair]
    exact (hper (lift (p.1 + q.1), lift (p.2 + q.2)) k1 k2).symm
  apply no_injective_zmod3_sq_in_so3 f hf_so3 hf_0 hf_add
  intro p q hpq
  have hdiff : f (p - q) = 1 := by
    have hmul : f (p - q) * f q = f q := by
      rw [← hf_add, sub_add_cancel, hpq]
    calc f (p - q) = f (p - q) * (f q * (f q)ᵀ) := by
          rw [isSO3_mul_transpose (hf_so3 q), Matrix.mul_one]
      _ = (f (p - q) * f q) * (f q)ᵀ := by rw [Matrix.mul_assoc]
      _ = f q * (f q)ᵀ := by rw [hmul]
      _ = 1 := isSO3_mul_transpose (hf_so3 q)
  obtain ⟨m, n, hm, hn⟩ := hall (lift (p - q).1, lift (p - q).2) hdiff
  have hzero : ∀ z : ZMod 3, ∀ k : ℤ, lift z = k → z = 0 := by
    intro z k hk
    fin_cases z
    · rfl
    · exfalso
      have h3 : (1 : ℝ) = 3 * (k : ℝ) := by
        change (1 / 3 : ℝ) = (k : ℝ) at hk; linarith
      have hk_int : (1 : ℤ) = 3 * k := by exact_mod_cast h3
      omega
    · exfalso
      have h3 : (2 : ℝ) = 3 * (k : ℝ) := by
        change (2 / 3 : ℝ) = (k : ℝ) at hk; linarith
      have hk_int : (2 : ℤ) = 3 * k := by exact_mod_cast h3
      omega
  have h1 : (p - q).1 = 0 := hzero _ m hm
  have h2 : (p - q).2 = 0 := hzero _ n hn
  exact sub_eq_zero.mp (Prod.ext h1 h2)

/-- §4.1 Exclusion of finite stabilizers on the horizon interior:
an orientation-preserving orthogonal `2×2` matrix fixing the unit inward normal `(1, 0)`
is the identity. -/
theorem so2_fix_unit_vec_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hOrth : Aᵀ * A = 1) (hDet : A.det = 1) (hFix : A *ᵥ ![1, 0] = ![1, 0]) :
    A = 1 := by
  have h00 : A 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hFix 0
  have h10 : A 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hFix 1
  have h01_eq : (Aᵀ * A) 0 1 = 0 := congrFun (congrFun hOrth 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, h00, h10,
    one_mul, zero_mul, add_zero] at h01_eq
  have h01 : A 0 1 = 0 := by simpa [Matrix.one_apply] using h01_eq
  rw [Matrix.det_fin_two, h00, h10, h01] at hDet
  have h11 : A 1 1 = 1 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- §4.1 Unimodularity at a smooth torus fixed point (corner):
the integer weight map `(m, n) ↦ (m * u.1 + n * v.1, m * u.2 + n * v.2)` on `ℤ × ℤ` is
bijective if and only if `VacuumLens.index u v = 1` (`|u.1 * v.2 - u.2 * v.1| = 1`). -/
theorem torus_weight_bijective_iff_index_one (u v : ℤ × ℤ) :
    Function.Bijective (fun p : ℤ × ℤ => (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2)) ↔
    VacuumLens.index u v = 1 := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2)
  let D : ℤ := u.1 * v.2 - u.2 * v.1
  constructor
  · rintro ⟨_, hsurj⟩
    obtain ⟨⟨a, b⟩, hab⟩ := hsurj (1, 0)
    obtain ⟨⟨c, d⟩, hcd⟩ := hsurj (0, 1)
    have h1 : a * u.1 + b * v.1 = 1 := congrArg Prod.fst hab
    have h2 : a * u.2 + b * v.2 = 0 := congrArg Prod.snd hab
    have h3 : c * u.1 + d * v.1 = 0 := congrArg Prod.fst hcd
    have h4 : c * u.2 + d * v.2 = 1 := congrArg Prod.snd hcd
    have hmul : (a * d - b * c) * D = 1 := by
      have : (a * d - b * c) * (u.1 * v.2 - u.2 * v.1) =
          (a * u.1 + b * v.1) * (c * u.2 + d * v.2) -
          (a * u.2 + b * v.2) * (c * u.1 + d * v.1) := by ring
      rw [this, h1, h2, h3, h4]; ring
    have hdvd : D ∣ 1 := ⟨a * d - b * c, by linarith⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with hD1 | hDm1
    · simp [VacuumLens.index, D, hD1]
    · simp [VacuumLens.index, D, hDm1]
  · intro hidx
    have hD_cases : D = 1 ∨ D = -1 := by
      unfold VacuumLens.index at hidx
      exact Int.natAbs_eq_iff.mp hidx
    let s : ℤ := D
    have hsD : s * D = 1 := by rcases hD_cases with h | h <;> simp [s, h]
    let g : ℤ × ℤ → ℤ × ℤ := fun q =>
      (s * (v.2 * q.1 - v.1 * q.2), s * (-u.2 * q.1 + u.1 * q.2))
    have hfg : Function.LeftInverse g f := by
      intro ⟨m, n⟩
      ext <;> dsimp [f, g]
      · calc s * (v.2 * (m * u.1 + n * v.1) - v.1 * (m * u.2 + n * v.2))
            = (s * D) * m := by dsimp [D]; ring
          _ = m := by rw [hsD, one_mul]
      · calc s * (-u.2 * (m * u.1 + n * v.1) + u.1 * (m * u.2 + n * v.2))
            = (s * D) * n := by dsimp [D]; ring
          _ = n := by rw [hsD, one_mul]
    have hgf : Function.RightInverse g f := by
      intro ⟨x, y⟩
      ext <;> dsimp [f, g]
      · calc s * (v.2 * x - v.1 * y) * u.1 + s * (-u.2 * x + u.1 * y) * v.1
            = (s * D) * x := by dsimp [D]; ring
          _ = x := by rw [hsD, one_mul]
      · calc s * (v.2 * x - v.1 * y) * u.2 + s * (-u.2 * x + u.1 * y) * v.2
            = (s * D) * y := by dsimp [D]; ring
          _ = y := by rw [hsD, one_mul]
    exact ⟨hfg.injective, hgf.surjective⟩

/-- Every vector participating in a unimodular pair (`VacuumLens.index u v = 1`) is primitive
(`Int.gcd u.1 u.2 = 1`). -/
theorem primitive_of_index_one {u v : ℤ × ℤ} (h : VacuumLens.index u v = 1) :
    Int.gcd u.1 u.2 = 1 := by
  have hdvd : (Int.gcd u.1 u.2 : ℤ) ∣ u.1 * v.2 - u.2 * v.1 :=
    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left u.1 u.2) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right u.1 u.2) _)
  have hnat : Int.gcd u.1 u.2 ∣ (u.1 * v.2 - u.2 * v.1).natAbs :=
    Int.ofNat_dvd_left.mp (dvd_trans hdvd (by simp))
  rw [show (u.1 * v.2 - u.2 * v.1).natAbs = 1 from h] at hnat
  exact Nat.eq_one_of_dvd_one hnat

end LocalSliceIsotropy

/-! ## 2. Simple connectedness of `N₄` and the 2D orbit quotient `B` (§4.2) -/

section QuotientSimpleConnectedness

private theorem pathHomotopic_cast {B : Type*} [TopologicalSpace B] {x y x' y' : B}
    {p q : Path x y} (h : Path.Homotopic p q) (hx : x' = x) (hy : y' = y) :
    Path.Homotopic (p.cast hx hy) (q.cast hx hy) := by
  subst hx; subst hy; exact h

/-- §4.2 Simple connectedness descends to any topological retract (`π ∘ s = id`):
if `π₁(E, s x₀)` is trivial, then `π₁(Σ, x₀)` is trivial. -/
theorem fundamentalGroup_subsingleton_of_retraction
    {E S_ty : Type*} [TopologicalSpace E] [TopologicalSpace S_ty]
    (s : S_ty → E) (hs : Continuous s) (π : E → S_ty) (hπ : Continuous π)
    (hret : ∀ x, π (s x) = x) (x₀ : S_ty)
    [Subsingleton (FundamentalGroup E (s x₀))] :
    Subsingleton (FundamentalGroup S_ty x₀) := by
  have hloop : ∀ γ : Path x₀ x₀, Path.Homotopic γ (Path.refl x₀) := by
    intro γ
    let γE : Path (s x₀) (s x₀) := γ.map hs
    have hE : (FundamentalGroup.fromPath ⟦γE⟧ : FundamentalGroup E (s x₀)) =
        FundamentalGroup.fromPath ⟦Path.refl (s x₀)⟧ := Subsingleton.elim _ _
    have hhomE : Path.Homotopic γE (Path.refl (s x₀)) :=
      Quotient.exact (congrArg FundamentalGroup.toPath hE)
    have hhomS : Path.Homotopic (γE.map hπ) ((Path.refl (s x₀)).map hπ) :=
      Path.Homotopic.map hhomE ⟨π, hπ⟩
    have hleft : γE.map hπ = γ.cast (hret x₀) (hret x₀) := by
      ext t; exact hret (γ t)
    have hright : (Path.refl (s x₀)).map hπ = (Path.refl x₀).cast (hret x₀) (hret x₀) := by
      ext t; exact hret x₀
    rw [hleft, hright] at hhomS
    have h1 := pathHomotopic_cast hhomS (hret x₀).symm (hret x₀).symm
    have hL : (γ.cast (hret x₀) (hret x₀)).cast (hret x₀).symm (hret x₀).symm = γ := by ext u; rfl
    have hR : ((Path.refl x₀).cast (hret x₀) (hret x₀)).cast (hret x₀).symm (hret x₀).symm =
        Path.refl x₀ := by ext u; rfl
    rwa [hL, hR] at h1
  constructor
  intro g₁ g₂
  have h1 : g₁.toPath = g₂.toPath := by
    refine Quotient.inductionOn₂ g₁.toPath g₂.toPath fun α₁ α₂ => ?_
    exact Quotient.sound ((hloop α₁).trans (hloop α₂).symm)
  exact congrArg FundamentalGroup.fromPath h1

/-- Restrict a path `γ : Path x y` to the affine subinterval `[a, b] ⊆ [0, 1]`. -/
def subpath {B : Type*} [TopologicalSpace B] {x y : B} (γ : Path x y)
    (a b : unitInterval) : Path (γ a) (γ b) where
  toFun u := γ ⟨(1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ), by
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    have ha1 : (a : ℝ) ≤ 1 := a.2.2
    have hb0 : 0 ≤ (b : ℝ) := b.2.1
    have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have hu0 : 0 ≤ (u : ℝ) := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    constructor <;> nlinarith⟩
  continuous_toFun := by
    refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by simp
  target' := by simp

/-- Straight-line reparametrization homotopy: `subpath γ a c` is homotopic rel endpoints to
`(subpath γ a b).trans (subpath γ b c)`. -/
theorem subpath_trans_homotopic {B : Type*} [TopologicalSpace B] {x y : B} (γ : Path x y)
    (a b c : unitInterval) :
    Path.Homotopic ((subpath γ a b).trans (subpath γ b c)) (subpath γ a c) := by
  let φ : unitInterval → ℝ := fun u =>
    if (u : ℝ) ≤ 1 / 2 then
      (1 - 2 * (u : ℝ)) * (a : ℝ) + (2 * (u : ℝ)) * (b : ℝ)
    else
      (1 - (2 * (u : ℝ) - 1)) * (b : ℝ) + (2 * (u : ℝ) - 1) * (c : ℝ)
  have hφ_cont : Continuous φ := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · fun_prop
    · fun_prop
    · intro u hu; simp [hu]
  have hφ_mem : ∀ u : unitInterval, φ u ∈ Icc (0 : ℝ) 1 := by
    intro u
    have ha0 := a.2.1; have ha1 := a.2.2
    have hb0 := b.2.1; have hb1 := b.2.2
    have hc0 := c.2.1; have hc1 := c.2.2
    have hu0 := u.2.1; have hu1 := u.2.2
    by_cases h : (u : ℝ) ≤ 1 / 2
    · simp only [φ, h, ↓reduceIte]; constructor <;> nlinarith
    · push Not at h; simp only [φ, h.not_ge, ↓reduceIte]; constructor <;> nlinarith
  let ψ : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ)
  have hψ_mem : ∀ u : unitInterval, ψ u ∈ Icc (0 : ℝ) 1 := by
    intro u
    have ha0 := a.2.1; have ha1 := a.2.2
    have hc0 := c.2.1; have hc1 := c.2.2
    have hu0 := u.2.1; have hu1 := u.2.2
    constructor <;> nlinarith
  refine Nonempty.intro
    { toFun := fun p => γ ⟨(1 - (p.1 : ℝ)) * φ p.2 + (p.1 : ℝ) * ψ p.2, by
        have ht0 := p.1.2.1; have ht1 := p.1.2.2
        have h10 := (hφ_mem p.2).1; have h11 := (hφ_mem p.2).2
        have h20 := (hψ_mem p.2).1; have h21 := (hψ_mem p.2).2
        constructor <;> nlinarith⟩
      continuous_toFun := by
        refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
        have h1 : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous (fun p : unitInterval × unitInterval => φ p.2) :=
          hφ_cont.comp continuous_snd
        have h3 : Continuous (fun p : unitInterval × unitInterval => ψ p.2) := by
          unfold ψ; fun_prop
        fun_prop
      map_zero_left := fun u => by
        change γ ⟨(1 - 0) * φ u + 0 * ψ u, _⟩ = ((subpath γ a b).trans (subpath γ b c)) u
        rw [Path.trans_apply]
        by_cases h : (u : ℝ) ≤ 1 / 2
        · simp only [h, ↓reduceIte, φ, subpath, Path.coe_mk_mk]
          congr 1; ext; simp
        · simp only [h, ↓reduceIte, φ, subpath, Path.coe_mk_mk]
          congr 1; ext; simp
      map_one_left := fun u => by
        change γ ⟨(1 - 1) * φ u + 1 * ψ u, _⟩ = subpath γ a c u
        simp only [subpath, Path.coe_mk_mk, ψ]
        congr 1; ext; simp
      prop' := fun t u hu => by
        rcases hu with rfl | rfl
        · have hφ0 : φ 0 = (a : ℝ) := by simp [φ]
          have hψ0 : ψ 0 = (a : ℝ) := by simp [ψ]
          rw [Path.coe_toContinuousMap, Path.source]
          change γ ⟨(1 - (t : ℝ)) * φ 0 + (t : ℝ) * ψ 0, _⟩ = γ a
          congr 1; ext; dsimp only; rw [hφ0, hψ0]; ring
        · have hφ1 : φ 1 = (c : ℝ) := by simp [φ]; norm_num
          have hψ1 : ψ 1 = (c : ℝ) := by simp [ψ]
          rw [Path.coe_toContinuousMap, Path.target]
          change γ ⟨(1 - (t : ℝ)) * φ 1 + (t : ℝ) * ψ 1, _⟩ = γ c
          congr 1; ext; dsimp only; rw [hφ1, hψ1]; ring }

/-- Uniform subdivision lemma for an open cover of `[0, 1]`: there exists `N ≥ 1` such that
every subinterval `[k/N, (k+1)/N]` lies inside a single open set of the cover. -/
private theorem exists_uniform_subdivision_unitInterval {ι : Type*} (U : ι → Set unitInterval)
    (hUo : ∀ i, IsOpen (U i)) (hcov : ∀ t : unitInterval, ∃ i, t ∈ U i) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : Fin N, ∃ i : ι,
      ∀ t : unitInterval, ((k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℕ) + 1 : ℝ) / N) → t ∈ U i := by
  have hball : ∀ t : unitInterval, ∃ i : ι, ∃ r : ℝ, 0 < r ∧
      ∀ s : unitInterval, |(s : ℝ) - (t : ℝ)| < r → s ∈ U i := by
    intro t
    obtain ⟨i, hi⟩ := hcov t
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hUo i) t hi
    refine ⟨i, r, hr, fun s hs => hsub ?_⟩
    simpa [Subtype.dist_eq, Real.dist_eq] using hs
  choose idx rad hrad hsub using hball
  let B : unitInterval → Set unitInterval := fun t => {s | |(s : ℝ) - (t : ℝ)| < rad t / 2}
  have hBo : ∀ t, IsOpen (B t) := fun t => by
    have : B t = Metric.ball t (rad t / 2) := by
      ext s; simp [B, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [this]; exact Metric.isOpen_ball
  obtain ⟨Sfin, hSfin⟩ := isCompact_univ.elim_finite_subcover B hBo
    (fun t _ => mem_iUnion.mpr ⟨t, by simp [B, hrad t]⟩)
  have hSnonempty : Sfin.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmem : (0 : unitInterval) ∈ ⋃ t ∈ Sfin, B t := hSfin (mem_univ 0)
    simp [hempty] at hmem
  let δ : ℝ := (Sfin.image (fun t => rad t / 2)).min' (hSnonempty.image _)
  have hδpos : 0 < δ := by
    have hmem : δ ∈ Sfin.image (fun t => rad t / 2) := Finset.min'_mem _ _
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
    rw [← ht]; linarith [hrad t]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0] at hN
    have : 0 < 1 / δ := one_div_pos.mpr hδpos
    linarith
  have h1N : (1 : ℝ) / (N : ℝ) < δ := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNr]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    linarith
  refine ⟨N, hNpos, fun k => ?_⟩
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hk_le : ((k : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNr]
    exact_mod_cast k.isLt.le
  let t₀ : unitInterval := ⟨(k : ℝ) / N, ⟨by positivity, hk_le⟩⟩
  have ht₀_cov : t₀ ∈ ⋃ t ∈ Sfin, B t := hSfin (mem_univ t₀)
  simp only [mem_iUnion] at ht₀_cov
  obtain ⟨c, hcS, ht₀c⟩ := ht₀_cov
  refine ⟨idx c, fun s ⟨hs1, hs2⟩ => hsub c s ?_⟩
  have hδle : δ ≤ rad c / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcS)
  have hdist1 : |(s : ℝ) - (t₀ : ℝ)| ≤ 1 / (N : ℝ) := by
    rw [abs_le]
    have hdiff : ((k : ℕ) + 1 : ℝ) / N - (k : ℝ) / N = 1 / N := by ring
    constructor <;> dsimp [t₀] <;> linarith
  have hdist2 : |(t₀ : ℝ) - (c : ℝ)| < rad c / 2 := ht₀c
  calc |(s : ℝ) - (c : ℝ)| = |((s : ℝ) - (t₀ : ℝ)) + ((t₀ : ℝ) - (c : ℝ))| := by ring_nf
    _ ≤ |(s : ℝ) - (t₀ : ℝ)| + |(t₀ : ℝ) - (c : ℝ)| := abs_add_le _ _
    _ < δ + rad c / 2 := by linarith
    _ ≤ rad c := by linarith

/-- §4.2 Simple connectedness descends to any quotient with path-connected fibers and local
continuous sections: if `q : X → B` is continuous and surjective, every fiber `q ⁻¹' {b}` is
path-connected, every point `b ∈ B` has an open neighborhood admitting a continuous section of
`q`, and `π₁(X, x)` is trivial for every `x : X`, then `π₁(B, b)` is trivial for every `b : B`. -/
theorem fundamentalGroup_subsingleton_of_connected_fiber_quotient
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (q : X → B) (hq : Continuous q)
    (hfib : ∀ b : B, IsPathConnected (q ⁻¹' {b}))
    (hsec : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ σ : B → X, ContinuousOn σ U ∧ ∀ y ∈ U, q (σ y) = y)
    (hX : ∀ x : X, Subsingleton (FundamentalGroup X x)) :
    ∀ b₀ : B, Subsingleton (FundamentalGroup B b₀) := by
  intro b₀
  have hloop : ∀ γ : Path b₀ b₀, Path.Homotopic γ (Path.refl b₀) := by
    intro γ
    choose U hUo hbU σ hσcont hσsec using hsec
    obtain ⟨N, hNpos, hsub⟩ := exists_uniform_subdivision_unitInterval
      (fun b : B => γ ⁻¹' U b) (fun b => (hUo b).preimage γ.continuous)
      (fun t => ⟨γ t, hbU (γ t)⟩)
    choose center hcenter using hsub
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let pt : (k : ℕ) → k ≤ N → unitInterval := fun k hk =>
      ⟨(k : ℝ) / N, ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hk)⟩⟩
    -- Vertical path inside the fiber `q ⁻¹' {b}` projects constantly to `b`.
    have hvert : ∀ (b : B) (x y : X), q x = b → q y = b →
        ∃ v : Path x y, ∀ u, q (v u) = b := by
      intro b x y hx hy
      exact (hfib b).joinedIn x hx y hy
    -- By induction on `m ≤ N`, build a path in `X` whose `q`-projection is homotopic to
    -- `subpath γ (pt 0 _) (pt m _)`.
    have hind : ∀ (m : ℕ) (hm : m ≤ N) (x₀ : X) (hx₀ : q x₀ = γ (pt 0 (Nat.zero_le N))),
        ∃ (xm : X) (hxm : q xm = γ (pt m hm)) (Γ : Path x₀ xm),
          Path.Homotopic ((Γ.map hq).cast hx₀.symm hxm.symm)
            (subpath γ (pt 0 (Nat.zero_le N)) (pt m hm)) := by
      intro m
      induction m with
      | zero =>
        intro hm x₀ hx₀
        refine ⟨x₀, hx₀, Path.refl x₀, ?_⟩
        have h1 : ((Path.refl x₀).map hq).cast hx₀.symm hx₀.symm =
            subpath γ (pt 0 (Nat.zero_le N)) (pt 0 hm) := by
          ext t
          simp [subpath, pt, hx₀]
        rw [h1]
      | succ m ih =>
        intro hm x₀ hx₀
        have hm' : m ≤ N := Nat.le_of_succ_le hm
        obtain ⟨xm, hxm, Γm, hhom_m⟩ := ih hm' x₀ hx₀
        let k : Fin N := ⟨m, hm⟩
        let c_k : B := center k
        let p_m : unitInterval := pt m hm'
        let p_s : unitInterval := pt (m + 1) hm
        let segB : Path (γ p_m) (γ p_s) := subpath γ p_m p_s
        have hseg_in : ∀ u : unitInterval, segB u ∈ U c_k := fun u => by
          apply hcenter k
          have hu0 := u.2.1; have hu1 := u.2.2
          have hle : (m : ℝ) / N ≤ ((m : ℝ) + 1) / N :=
            div_le_div_of_nonneg_right (by linarith) hNr.le
          constructor
          · change ((m : ℝ) / N) ≤ (1 - (u : ℝ)) * ((m : ℝ) / N) + (u : ℝ) * (((m + 1 : ℕ) : ℝ) / N)
            push_cast
            nlinarith
          · change (1 - (u : ℝ)) * ((m : ℝ) / N) + (u : ℝ) * (((m + 1 : ℕ) : ℝ) / N) ≤
              (((m : ℕ) + 1 : ℝ) / N)
            push_cast
            nlinarith
        let liftSeg : Path (σ c_k (γ p_m)) (σ c_k (γ p_s)) :=
          { toFun := fun u => σ c_k (segB u)
            continuous_toFun := (hσcont c_k).comp_continuous segB.continuous hseg_in
            source' := by simp [segB, subpath]
            target' := by simp [segB, subpath] }
        have hq_lift : ∀ u, q (liftSeg u) = segB u := fun u =>
          hσsec c_k (segB u) (hseg_in u)
        have hpm_in : γ p_m ∈ U c_k := segB.source ▸ hseg_in 0
        have hps_in : γ p_s ∈ U c_k := segB.target ▸ hseg_in 1
        obtain ⟨v, hv⟩ := hvert (γ p_m) xm (σ c_k (γ p_m)) hxm (hσsec c_k _ hpm_in)
        let Γ_next : Path x₀ (σ c_k (γ p_s)) := (Γm.trans v).trans liftSeg
        have hq_xs : q (σ c_k (γ p_s)) = γ p_s := hσsec c_k _ hps_in
        refine ⟨σ c_k (γ p_s), hq_xs, Γ_next, ?_⟩
        have hcast_eq : (Γ_next.map hq).cast hx₀.symm hq_xs.symm =
            (((Γm.map hq).cast hx₀.symm hxm.symm).trans (Path.refl (γ p_m))).trans segB := by
          ext u
          simp only [Γ_next, Path.cast_coe, Path.map_trans, Path.trans_apply, Path.map_coe,
            Function.comp_apply, Path.refl_apply]
          split_ifs
          · rfl
          · exact hv _
          · exact hq_lift _
        rw [hcast_eq]
        have h1 : Path.Homotopic (((Γm.map hq).cast hx₀.symm hxm.symm).trans (Path.refl (γ p_m)))
            ((Γm.map hq).cast hx₀.symm hxm.symm) :=
          Path.Homotopic.trans_refl _
        have h2 : Path.Homotopic
            ((((Γm.map hq).cast hx₀.symm hxm.symm).trans (Path.refl (γ p_m))).trans segB)
            ((subpath γ (pt 0 (Nat.zero_le N)) p_m).trans segB) :=
          Path.Homotopic.hcomp (h1.trans hhom_m) (Path.Homotopic.refl segB)
        exact h2.trans (subpath_trans_homotopic γ (pt 0 (Nat.zero_le N)) p_m p_s)
    obtain ⟨x₀, hx₀⟩ := (hfib b₀).nonempty
    have hpt0 : pt 0 (Nat.zero_le N) = 0 := by ext; simp [pt]
    have hptN : pt N le_rfl = 1 := by ext; simp [pt, div_self hNr.ne']
    have hx₀' : q x₀ = γ (pt 0 (Nat.zero_le N)) := by rw [hpt0, γ.source]; exact hx₀
    obtain ⟨xN, hxN, Γ, hhom⟩ := hind N le_rfl x₀ hx₀'
    have hxN' : q xN = b₀ := by rw [hxN, hptN, γ.target]
    obtain ⟨v_close, hv_close⟩ := hvert b₀ xN x₀ hxN' hx₀
    let loopX : Path x₀ x₀ := Γ.trans v_close
    have hloop_triv : (FundamentalGroup.fromPath ⟦loopX⟧ : FundamentalGroup X x₀) =
        FundamentalGroup.fromPath ⟦Path.refl x₀⟧ := (hX x₀).elim _ _
    have hloop_hom : Path.Homotopic loopX (Path.refl x₀) :=
      Quotient.exact (congrArg FundamentalGroup.toPath hloop_triv)
    have hq_hom : Path.Homotopic (loopX.map hq) ((Path.refl x₀).map hq) :=
      Path.Homotopic.map hloop_hom ⟨q, hq⟩
    have hq_cast : Path.Homotopic ((loopX.map hq).cast hx₀.symm hx₀.symm) (Path.refl b₀) := by
      have h := pathHomotopic_cast hq_hom hx₀.symm hx₀.symm
      have hr : ((Path.refl x₀).map hq).cast hx₀.symm hx₀.symm = Path.refl b₀ := by
        ext u; exact hx₀
      rwa [hr] at h
    have hloop_eq : (loopX.map hq).cast hx₀.symm hx₀.symm =
        ((Γ.map hq).cast hx₀.symm hxN'.symm).trans (Path.refl b₀) := by
      ext u
      simp only [loopX, Path.cast_coe, Path.map_trans, Path.trans_apply, Path.map_coe,
        Function.comp_apply, Path.refl_apply]
      split_ifs
      · rfl
      · exact hv_close _
    have h0eq : b₀ = γ (pt 0 (Nat.zero_le N)) := by rw [hpt0, γ.source]
    have hNeq : b₀ = γ (pt N le_rfl) := by rw [hptN, γ.target]
    have hsub_eq : subpath γ (pt 0 (Nat.zero_le N)) (pt N le_rfl) = γ.cast h0eq.symm hNeq.symm := by
      ext u
      simp only [subpath, hpt0, hptN, Path.cast_coe, Path.coe_mk_mk]
      congr 1; ext; simp
    have hhom_γ : Path.Homotopic ((Γ.map hq).cast hx₀.symm hxN'.symm) γ := by
      have h := pathHomotopic_cast hhom h0eq hNeq
      rw [hsub_eq] at h
      have hL : ((Γ.map hq).cast hx₀'.symm hxN.symm).cast h0eq hNeq =
          (Γ.map hq).cast hx₀.symm hxN'.symm := by ext u; rfl
      have hR : (γ.cast h0eq.symm hNeq.symm).cast h0eq hNeq = γ := by ext u; rfl
      rwa [hL, hR] at h
    exact (Path.Homotopic.trans_refl γ).symm.trans
      ((Path.Homotopic.hcomp hhom_γ.symm (Path.Homotopic.refl _)).trans
        (hloop_eq ▸ hq_cast))
  constructor
  intro g₁ g₂
  have h1 : g₁.toPath = g₂.toPath := by
    refine Quotient.inductionOn₂ g₁.toPath g₂.toPath fun α₁ α₂ => ?_
    exact Quotient.sound ((hloop α₁).trans (hloop α₂).symm)
  exact congrArg FundamentalGroup.fromPath h1

end QuotientSimpleConnectedness

/-! ## 3. Absence of finite exceptional stabilizers (§4.3) -/

section FiniteExceptionalObstruction

/-- Any group homomorphism `φ : G →* H` vanishing on a set `S ⊆ G` whose normal closure is all
of `G` is identically trivial. -/
theorem hom_eq_one_of_normalClosure_eq_top {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (S : Set G) (hGen : Subgroup.normalClosure S = ⊤)
    (hVan : ∀ s ∈ S, φ s = 1) :
    ∀ g : G, φ g = 1 := by
  have hle : Subgroup.normalClosure S ≤ φ.ker :=
    Subgroup.normalClosure_le_normal fun s hs => hVan s hs
  intro g
  have hmem : g ∈ φ.ker := hle (hGen ▸ Subgroup.mem_top g)
  exact hmem

/-- §4.3 Winding-number obstruction to interior finite exceptional stabilizers `ℤ/mℤ` (`m > 1`):
if the axis and horizon meridians `S ⊆ G` normally generate `G = π₁(N̄₄ \ O)` and a modular
monodromy homomorphism `φ : G →* Multiplicative (ZMod m)` vanishes on every meridian in `S`,
then no loop `γ ∈ G` can have unit winding number `1 ∈ ZMod m`. -/
theorem no_finite_exceptional_stabilizer {G : Type*} [Group G] {m : ℕ} (hm : 1 < m)
    (φ : G →* Multiplicative (ZMod m)) (S : Set G)
    (hGen : Subgroup.normalClosure S = ⊤) (hMeridian : ∀ s ∈ S, φ s = 1) :
    ¬ ∃ γ : G, φ γ = Multiplicative.ofAdd (1 : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  rintro ⟨γ, hγ⟩
  have htriv : φ γ = 1 := hom_eq_one_of_normalClosure_eq_top φ S hGen hMeridian γ
  rw [htriv] at hγ
  have h01 : (0 : ZMod m) = (1 : ZMod m) := Multiplicative.ofAdd.injective hγ
  exact zero_ne_one h01

end FiniteExceptionalObstruction

/-! ## 4. Horizon quotient interval and finite rod decomposition bridge (§4.4) -/

section RodDecomposition

/-- Unit circle `S¹ = {(x, y) ∈ ℝ² | x² + y² = 1}` modeling the outer boundary `∂B` of the
2D disk quotient. -/
abbrev UnitCircle : Type := {z : ℝ × ℝ // z.1 ^ 2 + z.2 ^ 2 = 1}

/-- Stereographic projection homeomorphism from the punctured circle `S¹ \ {(-1, 0)}` onto `ℝ`. -/
def unitCircle_punctured_homeomorph_real :
    {z : UnitCircle // z.1 ≠ (-1, 0)} ≃ₜ ℝ where
  toFun z := z.1.1.2 / (1 + z.1.1.1)
  invFun t :=
    ⟨⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      field_simp [hpos.ne']
      ring⟩, by
      intro heq
      have h1 : (1 - t ^ 2) / (1 + t ^ 2) = -1 := congrArg Prod.fst heq
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hmul := (div_eq_iff hpos.ne').mp h1
      linarith⟩
  left_inv z := by
    ext
    · have hne : 1 + z.1.1.1 ≠ 0 := by
        intro h0
        have hx : z.1.1.1 = -1 := by linarith
        have hy2 : z.1.1.2 ^ 2 = 0 := by nlinarith [z.1.2]
        have hy : z.1.1.2 = 0 := sq_eq_zero_iff.mp hy2
        exact z.2 (Prod.ext hx hy)
      have hsq : z.1.1.1 ^ 2 + z.1.1.2 ^ 2 = 1 := z.1.2
      have hden : 1 + (z.1.1.2 / (1 + z.1.1.1)) ^ 2 ≠ 0 := by positivity
      dsimp only
      field_simp [hne, hden]
      nlinarith
    · have hne : 1 + z.1.1.1 ≠ 0 := by
        intro h0
        have hx : z.1.1.1 = -1 := by linarith
        have hy2 : z.1.1.2 ^ 2 = 0 := by nlinarith [z.1.2]
        have hy : z.1.1.2 = 0 := sq_eq_zero_iff.mp hy2
        exact z.2 (Prod.ext hx hy)
      have hsq : z.1.1.1 ^ 2 + z.1.1.2 ^ 2 = 1 := z.1.2
      have hden : 1 + (z.1.1.2 / (1 + z.1.1.1)) ^ 2 ≠ 0 := by positivity
      have hid : (1 + z.1.1.1) ^ 2 + z.1.1.2 ^ 2 = 2 * (1 + z.1.1.1) := by linarith
      dsimp only
      field_simp [hne, hden]
      rw [hid]; ring
  right_inv t := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    dsimp only
    field_simp [hpos.ne']
    ring
  continuous_toFun := by
    have hcont1 : Continuous (fun z : {z : UnitCircle // z.1 ≠ (-1, 0)} => z.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hcont2 : Continuous (fun z : {z : UnitCircle // z.1 ≠ (-1, 0)} => 1 + z.1.1.1) :=
      continuous_const.add (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    refine hcont1.div hcont2 fun z h0 => ?_
    have hx : z.1.1.1 = -1 := by linarith
    have hy : z.1.1.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [z.1.2])
    exact z.2 (Prod.ext hx hy)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hden : Continuous (fun t : ℝ => 1 + t ^ 2) := by fun_prop
    have hne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    exact (Continuous.div (by fun_prop) hden hne).prodMk (Continuous.div (by fun_prop) hden hne)

/-- §4.4 Horizon quotient interval theorem:
every nonempty compact connected subset `K` of the boundary circle `S¹` disjoint from the
asymptotic point `(-1, 0)` (modeling `∂_∞ B`) is homeomorphic to a closed bounded interval
`Icc a b` (`a ≤ b`), ruling out `I_H ≃ S¹`. -/
theorem connected_compact_proper_subset_of_unitCircle_is_interval
    (K : Set UnitCircle) (hKne : K.Nonempty) (hKc : IsCompact K) (hKconn : IsConnected K)
    (hDisj : ∀ z ∈ K, z.1 ≠ (-1, 0)) :
    ∃ a b : ℝ, a ≤ b ∧ Nonempty (K ≃ₜ Icc a b) := by
  let e := unitCircle_punctured_homeomorph_real
  let f : K → ℝ := fun z => e ⟨z.1, hDisj z.1 z.2⟩
  have hf_cont : Continuous f :=
    e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 := e.injective hxy
    exact Subtype.ext (congrArg (fun p : {z : UnitCircle // z.1 ≠ (-1, 0)} => p.1) h1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : Nonempty K := hKne.to_subtype
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hKconn
  have himg_comp : IsCompact (range f) := isCompact_range hf_cont
  have himg_conn : IsConnected (range f) := isConnected_range hf_cont
  have himg_ne : (range f).Nonempty := himg_conn.nonempty
  obtain ⟨a, ha_mem, ha_min⟩ := himg_comp.exists_isMinOn himg_ne continuousOn_id
  obtain ⟨b, hb_mem, hb_max⟩ := himg_comp.exists_isMaxOn himg_ne continuousOn_id
  have hab : a ≤ b := ha_min hb_mem
  have hrange_eq : range f = Icc a b := by
    refine Subset.antisymm (fun x hx => ⟨ha_min hx, hb_max hx⟩) ?_
    exact himg_conn.isPreconnected.Icc_subset ha_mem hb_mem
  let g : K → Icc a b := fun z => ⟨f z, hrange_eq ▸ mem_range_self z⟩
  have hg_cont : Continuous g := hf_cont.subtype_mk _
  have hg_inj : Function.Injective g := fun x y hxy => hf_inj (congrArg Subtype.val hxy)
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← hrange_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩
  exact ⟨a, b, hab, ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
    hg_cont⟩⟩

/-- Canonical sign normalization of a primitive integer vector `v : ℤ × ℤ` matching
`WeylBlackLens.AxialEnd.primitive` (`0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2)`). -/
def normalizePrimitive (v : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2) then v else (-v.1, -v.2)

theorem normalizePrimitive_spec {v : ℤ × ℤ} (hprim : Int.gcd v.1 v.2 = 1) :
    let u := normalizePrimitive v
    Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2) := by
  dsimp only [normalizePrimitive]
  by_cases h : 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)
  · simp [h, hprim]
  · simp only [h, ↓reduceIte]
    have hgcd : Int.gcd (-v.1) (-v.2) = 1 := by simpa [Int.gcd] using hprim
    refine ⟨hgcd, ?_⟩
    push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · left; omega
    · right
      have hv2_ne : v.2 ≠ 0 := by
        intro h0
        rw [heq, h0] at hprim
        norm_num at hprim
      have hv2_le : v.2 ≤ 0 := h.2 heq
      exact ⟨by omega, by omega⟩

theorem index_normalizePrimitive_left (u v : ℤ × ℤ) :
    VacuumLens.index (normalizePrimitive u) v = VacuumLens.index u v := by
  dsimp only [normalizePrimitive, VacuumLens.index]
  split_ifs
  · rfl
  · have : -u.1 * v.2 - -u.2 * v.1 = -(u.1 * v.2 - u.2 * v.1) := by ring
    rw [this, Int.natAbs_neg]

theorem index_normalizePrimitive_right (u v : ℤ × ℤ) :
    VacuumLens.index u (normalizePrimitive v) = VacuumLens.index u v := by
  dsimp only [normalizePrimitive, VacuumLens.index]
  split_ifs
  · rfl
  · have : u.1 * -v.2 - u.2 * -v.1 = -(u.1 * v.2 - u.2 * v.1) := by ring
    rw [this, Int.natAbs_neg]

/-- §4.4 Finite rod chain specification on one side `d : End` of the horizon `[0, h]`:
an ordered strictly increasing finite sequence of turning points `h = z₀ < z₁ < ⋯ < z_k`
together with primitive integer rod directions whose adjacent pairs are unimodular and whose
outermost direction matches `d.standard`. -/
structure RodChainSpec (h : ℝ) (d : End) where
  count : ℕ
  pos : Fin (count + 1) → ℝ
  dir : Fin (count + 1) → ℤ × ℤ
  strictMono : StrictMono pos
  start_eq : pos 0 = h
  outer_eq : dir (Fin.last count) = d.standard
  primitive : ∀ i, Int.gcd (dir i).1 (dir i).2 = 1
  unimodular : ∀ i : Fin count, VacuumLens.index (dir i.castSucc) (dir i.succ) = 1

/-- Convert a finite rod chain specification into `WeylBlackLens.Chain` with canonical
sign-normalized primitive directions. -/
def RodChainSpec.toChain {h : ℝ} {d : End} (spec : RodChainSpec h d) : Chain where
  sites := Finset.univ.image spec.pos
  rod := fun x =>
    if hx : ∃ i : Fin (spec.count + 1), spec.pos i = x then
      normalizePrimitive (spec.dir hx.choose)
    else
      d.standard
  tip := spec.pos (Fin.last spec.count)

theorem RodChainSpec.rod_at_pos {h : ℝ} {d : End} (spec : RodChainSpec h d)
    (i : Fin (spec.count + 1)) :
    spec.toChain.rod (spec.pos i) = normalizePrimitive (spec.dir i) := by
  dsimp only [RodChainSpec.toChain]
  have hex : ∃ j : Fin (spec.count + 1), spec.pos j = spec.pos i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  have heq : hex.choose = i := spec.strictMono.injective hex.choose_spec
  rw [heq]

/-- §4.4 Bridge theorem to `WeylBlackLens.AxialEnd` and `VacuumLens.Side.lattice`:
every `RodChainSpec h d` produces a `WeylBlackLens.Chain` satisfying every combinatorial and
lattice condition of `WeylBlackLens.AxialEnd` (`start`, `last`, `bounds`, `far`, `primitive`,
and `basis`). -/
theorem RodChainSpec.axialEnd_lattice {h : ℝ} {d : End} (spec : RodChainSpec h d) :
    let C := spec.toChain
    h ∈ C.sites ∧
    C.tip ∈ C.sites ∧
    (∀ x ∈ C.sites, h ≤ x ∧ x ≤ C.tip) ∧
    C.rod C.tip = d.standard ∧
    (∀ x ∈ C.sites, Int.gcd (C.rod x).1 (C.rod x).2 = 1 ∧
      (0 < (C.rod x).1 ∨ (C.rod x).1 = 0 ∧ 0 < (C.rod x).2)) ∧
    (∀ x ∈ C.sites, ∀ y ∈ C.sites, adjacent C.sites x y →
      VacuumLens.index (C.rod x) (C.rod y) = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : spec.pos 0 ∈ spec.toChain.sites :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    rwa [spec.start_eq] at hm
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last spec.count))
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, ?_⟩
    · calc h = spec.pos 0 := spec.start_eq.symm
        _ ≤ spec.pos i := spec.strictMono.monotone (Fin.zero_le i)
    · exact spec.strictMono.monotone (Fin.le_last i)
  · dsimp only [RodChainSpec.toChain]
    have h1 := spec.rod_at_pos (Fin.last spec.count)
    dsimp only [RodChainSpec.toChain] at h1
    rw [h1, spec.outer_eq]
    cases d <;> simp [End.standard, normalizePrimitive]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [spec.rod_at_pos i]
    exact normalizePrimitive_spec (spec.primitive i)
  · intro x hx y hy ⟨hxy, hno⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i < j := spec.strictMono.lt_iff_lt.mp hxy
    have hsucc : j.val = i.val + 1 := by
      by_contra hne
      have hlt : i.val + 1 < j.val := by omega
      let k : Fin (spec.count + 1) := ⟨i.val + 1, by omega⟩
      have hik : i < k := by change i.val < i.val + 1; omega
      have hkj : k < j := hlt
      have hk_mem : spec.pos k ∈ spec.toChain.sites :=
        Finset.mem_image_of_mem _ (Finset.mem_univ k)
      rcases hno (spec.pos k) hk_mem with hle | hge
      · exact not_lt_of_ge hle (spec.strictMono hik)
      · exact not_lt_of_ge hge (spec.strictMono hkj)
    let idx : Fin spec.count := ⟨i.val, by omega⟩
    have hi_eq : i = idx.castSucc := Fin.ext rfl
    have hj_eq : j = idx.succ := Fin.ext hsucc
    rw [spec.rod_at_pos i, spec.rod_at_pos j, index_normalizePrimitive_left,
      index_normalizePrimitive_right, hi_eq, hj_eq]
    exact spec.unimodular idx

end RodDecomposition

end

end TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
