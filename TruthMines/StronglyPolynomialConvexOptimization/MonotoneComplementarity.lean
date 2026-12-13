module

public import TruthMines.Core.Optimization.FarkasAndSlackDuality
public import TruthMines.StronglyPolynomialConvexOptimization.MonotoneMatricesAndCongruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Linear Complementarity: Duality, Cottle Stationarity, Circuits, and Polyhedrality

Formalizes the core theory of the monotone linear complementarity problem (`z ≥ 0`,
`w = M z + q ≥ 0`, `zᵀ w = 0` with `M + Mᵀ ⪰ 0`) from Section 6 (`§6.1`–`§6.2`) of
*Strongly polynomial linear programming* over every ordered field `K`:

1. **Coordinatewise Complementarity and Ordered-Field Linear-Feasibility Dichotomy
   (`monotoneLCPSolution_iff_coordwise`, `monotoneLCP_linearFeasible_or_certificate`,
   `monotoneLCP_certificate_excludes_linearFeasible`, `monotoneLCP_certificate_excludes_solution`)**:
   Either `∃ z ≥ 0, M z + q ≥ 0`, or there exists a dual infeasibility certificate
   `u ≥ 0`, `Mᵀ u ≤ 0`, `qᵀ u < 0` (and normalized `qᵀ u = -1`).
2. **Cottle's Quadratic-Stationarity Theorem (`cottle_lcp_of_stationarity`)**:
   Any feasible point `z ≥ 0`, `w = M z + q ≥ 0` satisfying first-order LP-duality stationarity
   `w + Mᵀ z = v + Mᵀ u` (`u, v ≥ 0`, `wᵀ u = 0`, `zᵀ v = 0`) for the quadratic gap `zᵀ (M z + q)`
   satisfies the three-term identity `zᵀ w + uᵀ v + (z - u)ᵀ M (z - u) = 0`, forcing `zᵀ w = 0`.
3. **Minimal-Support LCP Solution Circuit Theorem (`exists_minimalSupport_monotoneLCP`,
   `minimalSupport_monotoneLCP_homogeneous_zero`, `minimalSupport_monotoneLCP_circuit_unique`)**:
   In the homogenized LCP subspace `W = {(z, M z + α q)}`, every solution with `α = 1` of minimal
   combined support in `Fin N ⊕ Fin N` spans a 1-dimensional circuit on its support.
4. **Mangasarian's Polyhedral Characterization of the Full Monotone LCP Solution Set
   (`mangasarian_monotoneLCP_gap_decomp`, `mangasarian_monotoneLCP_polyhedral_iff`,
   `monotoneLCPSolution_convex_comb`)**:
   Given one solution `z_*` of a monotone LCP, on the linear region `z ≥ 0 ∧ M z + q ≥ 0` the
   quadratic complementarity condition `zᵀ (M z + q) = 0` is equivalent to the **linear** system
   `zᵀ (M z_* + q) = 0 ∧ z_*ᵀ (M z + q) = 0 ∧ (M + Mᵀ) (z - z_*) = 0`; in particular, the full
   solution set of a monotone LCP is a convex polyhedron.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix TruthMines.Core.Optimization
open scoped BigOperators Matrix

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linear feasibility of the LCP constraints `z ≥ 0` and `w = M z + q ≥ 0`. -/
def MonotoneLCPLinearFeasible {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q z : Fin N → K) : Prop :=
  0 ≤ z ∧ 0 ≤ M *ᵥ z + q

/-- Exact solution of the linear complementarity problem `z ≥ 0`, `M z + q ≥ 0`, `zᵀ (M z + q) = 0`. -/
def MonotoneLCPSolution {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q z : Fin N → K) : Prop :=
  0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ z ⬝ᵥ (M *ᵥ z + q) = 0

/-- Infeasibility certificate `u ≥ 0`, `Mᵀ u ≤ 0`, `qᵀ u < 0` from Theorem 6.1 (`\ref{thm:lcp}`). -/
def MonotoneLCPCertificate {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q u : Fin N → K) : Prop :=
  0 ≤ u ∧ M.transpose *ᵥ u ≤ 0 ∧ q ⬝ᵥ u < 0

/-- Under nonnegativity `z ≥ 0` and `w = M z + q ≥ 0`, `zᵀ w = 0` iff `z_i w_i = 0` for all `i`. -/
theorem monotoneLCPSolution_iff_coordwise {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q z : Fin N → K) :
    MonotoneLCPSolution M q z ↔
      0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ ∀ i : Fin N, z i * (M *ᵥ z + q) i = 0 := by
  refine ⟨fun ⟨hz, hw, hdot⟩ => ⟨hz, hw, fun i => ?_⟩,
    fun ⟨hz, hw, hcoord⟩ => ⟨hz, hw, ?_⟩⟩
  · have hle : z i * (M *ᵥ z + q) i ≤ ∑ j : Fin N, z j * (M *ᵥ z + q) j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hz j) (hw j)) (Finset.mem_univ i)
    exact le_antisymm (hle.trans_eq hdot) (mul_nonneg (hz i) (hw i))
  · exact Finset.sum_eq_zero fun i _ => hcoord i

/-- Every LCP certificate `u ≥ 0`, `Mᵀ u ≤ 0`, `qᵀ u < 0` excludes linear feasibility of
`z ≥ 0 ∧ M z + q ≥ 0`. -/
theorem monotoneLCP_certificate_excludes_linearFeasible {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) {u : Fin N → K}
    (hu : MonotoneLCPCertificate M q u) : ¬ ∃ z : Fin N → K, MonotoneLCPLinearFeasible M q z := by
  rcases hu with ⟨hu0, hMu, hqu⟩
  rintro ⟨z, hz0, hw0⟩
  have h1 : 0 ≤ u ⬝ᵥ (M *ᵥ z + q) := dotProduct_nonneg_of_nonneg hu0 hw0
  have h2 : u ⬝ᵥ (M *ᵥ z) ≤ 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hnonpos : ∀ i, (M.transpose *ᵥ u) i * z i ≤ 0 := fun i =>
      mul_nonpos_of_nonpos_of_nonneg (hMu i) (hz0 i)
    exact Finset.sum_nonpos fun i _ => hnonpos i
  rw [dotProduct_add, dotProduct_comm u q] at h1
  linarith

/-- Every LCP certificate excludes any LCP solution. -/
theorem monotoneLCP_certificate_excludes_solution {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) {u : Fin N → K}
    (hu : MonotoneLCPCertificate M q u) : ¬ ∃ z : Fin N → K, MonotoneLCPSolution M q z := by
  rintro ⟨z, hz, hw, _⟩
  exact monotoneLCP_certificate_excludes_linearFeasible M q hu ⟨z, hz, hw⟩

/-- **Ordered-Field LCP Linear-Feasibility Dichotomy**:
Either the linear constraints `z ≥ 0 ∧ M z + q ≥ 0` are feasible over `K`, or there exists a
normalized certificate `u ≥ 0`, `Mᵀ u ≤ 0`, `qᵀ u = -1` (hence `MonotoneLCPCertificate M q u`). -/
theorem monotoneLCP_linearFeasible_or_certificate {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    (∃ z : Fin N → K, MonotoneLCPLinearFeasible M q z) ∨
      (∃ u : Fin N → K, MonotoneLCPCertificate M q u ∧ q ⬝ᵥ u = -1) := by
  let A : Matrix (Fin N ⊕ Fin N) (Fin N) K := Matrix.of fun r j =>
    match r with
    | .inl i => if i = j then -1 else 0
    | .inr i => -M i j
  let b : Fin N ⊕ Fin N → K := fun r =>
    match r with
    | .inl _ => 0
    | .inr i => q i
  rcases Farkas.alternative N (Fin N ⊕ Fin N) A b with ⟨z, hz⟩ | ⟨y, hy0, hAy, hby⟩
  · refine Or.inl ⟨z, fun i => ?_, fun i => ?_⟩
    · have hi := hz (.inl i)
      have hval : (A *ᵥ z) (.inl i) = -z i := by simp [A, Matrix.mulVec, dotProduct]
      rw [hval] at hi
      exact neg_nonpos.mp hi
    · have hi := hz (.inr i)
      have hval : (A *ᵥ z) (.inr i) = -(M *ᵥ z) i := by
        simp [A, Matrix.mulVec, dotProduct]
      rw [hval] at hi
      change 0 ≤ (M *ᵥ z) i + q i
      linarith
  · let v : Fin N → K := fun i => y (.inl i)
    let u₀ : Fin N → K := fun i => y (.inr i)
    have hqu₀ : q ⬝ᵥ u₀ < 0 := by
      have hdecomp : b ⬝ᵥ y = q ⬝ᵥ u₀ := by
        change (∑ r : Fin N ⊕ Fin N, b r * y r) = _
        rw [Fintype.sum_sum_type]
        simp [b, u₀, dotProduct]
      rwa [← hdecomp]
    have hMu₀ : M.transpose *ᵥ u₀ ≤ 0 := by
      intro j
      have hj := congrFun hAy j
      have hdecomp : (A.transpose *ᵥ y) j = -v j - (M.transpose *ᵥ u₀) j := by
        change (∑ r : Fin N ⊕ Fin N, A r j * y r) = _
        rw [Fintype.sum_sum_type]
        have hv_eq : (∑ i : Fin N, (if i = j then (-1 : K) else 0) * y (.inl i)) = -v j := by
          simp [v]
        simp only [A, Matrix.of_apply, hv_eq, neg_mul, Finset.sum_neg_distrib]
        change -v j + -(M.transpose *ᵥ u₀) j = _
        ring
      rw [hdecomp, Pi.zero_apply] at hj
      have hv0 : 0 ≤ v j := hy0 (.inl j)
      change (M.transpose *ᵥ u₀) j ≤ 0
      linarith
    let scale : K := (-(q ⬝ᵥ u₀))⁻¹
    have hscale_pos : 0 < scale := inv_pos.mpr (neg_pos.mpr hqu₀)
    let u : Fin N → K := scale • u₀
    have hu_nonneg : 0 ≤ u := fun i => mul_nonneg hscale_pos.le (hy0 (.inr i))
    have hMu : M.transpose *ᵥ u ≤ 0 := by
      rw [Matrix.mulVec_smul]
      exact fun i => mul_nonpos_of_nonneg_of_nonpos hscale_pos.le (hMu₀ i)
    have hqu : q ⬝ᵥ u = -1 := by
      dsimp [u, scale]
      rw [dotProduct_smul, smul_eq_mul]
      field_simp [hqu₀.ne]
    exact Or.inr ⟨u, ⟨hu_nonneg, hMu, by linarith⟩, hqu⟩

/-! ## Cottle's Quadratic-Stationarity Theorem -/

/-- **Cottle's Three-Term Stationarity Identity (`quadratic.tex`, §6.1)**:
If `(M *ᵥ z + q) + Mᵀ *ᵥ z = v + Mᵀ *ᵥ u` with `(M *ᵥ z + q)ᵀ u = 0` and `zᵀ v = 0`, then
`zᵀ (M *ᵥ z + q) + uᵀ v + (z - u)ᵀ M (z - u) = 0`. -/
theorem cottle_stationarity_identity {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q z u v : Fin N → K)
    (hstat : (M *ᵥ z + q) + M.transpose *ᵥ z = v + M.transpose *ᵥ u)
    (hwu : (M *ᵥ z + q) ⬝ᵥ u = 0) (hzv : z ⬝ᵥ v = 0) :
    z ⬝ᵥ (M *ᵥ z + q) + u ⬝ᵥ v + (z - u) ⬝ᵥ (M *ᵥ (z - u)) = 0 := by
  let w := M *ᵥ z + q
  have hdot := congrArg ((z - u) ⬝ᵥ ·) hstat
  have hlhs : (z - u) ⬝ᵥ (w + M.transpose *ᵥ z) =
      z ⬝ᵥ w - w ⬝ᵥ u + z ⬝ᵥ (M *ᵥ z) - u ⬝ᵥ (M.transpose *ᵥ z) := by
    rw [sub_dotProduct, dotProduct_add u, dotProduct_add z, dotProduct_comm u w,
      quadForm_transpose M z]
    ring
  have hrhs : (z - u) ⬝ᵥ (v + M.transpose *ᵥ u) =
      z ⬝ᵥ v - u ⬝ᵥ v + z ⬝ᵥ (M.transpose *ᵥ u) - u ⬝ᵥ (M *ᵥ u) := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, quadForm_transpose M u]
    ring
  have hquad : (z - u) ⬝ᵥ (M *ᵥ (z - u)) =
      z ⬝ᵥ (M *ᵥ z) - u ⬝ᵥ (M *ᵥ z) - z ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have htr₁ : u ⬝ᵥ (M.transpose *ᵥ z) = z ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have htr₂ : z ⬝ᵥ (M.transpose *ᵥ u) = u ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  change z ⬝ᵥ w + u ⬝ᵥ v + (z - u) ⬝ᵥ (M *ᵥ (z - u)) = 0
  change w ⬝ᵥ u = 0 at hwu
  rw [hlhs, hrhs, htr₁, htr₂, hwu, hzv] at hdot
  linarith

/-- **Cottle's Monotone LCP Stationarity Theorem (`quadratic.tex`, §6.1)**:
For monotone `M`, any linearly feasible `z` satisfying the linearized LP-duality optimality
system `(M z + q) + Mᵀ z = v + Mᵀ u` with `u, v ≥ 0`, `(M z + q)ᵀ u = 0`, and `zᵀ v = 0` is an
exact solution of the monotone LCP. -/
theorem cottle_lcp_of_stationarity {N : Nat} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsMonotoneMatrix M) {q z u v : Fin N → K}
    (hz : 0 ≤ z) (hw : 0 ≤ M *ᵥ z + q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hstat : (M *ᵥ z + q) + M.transpose *ᵥ z = v + M.transpose *ᵥ u)
    (hwu : (M *ᵥ z + q) ⬝ᵥ u = 0) (hzv : z ⬝ᵥ v = 0) :
    MonotoneLCPSolution M q z := by
  have hid := cottle_stationarity_identity M q z u v hstat hwu hzv
  have h1 : 0 ≤ z ⬝ᵥ (M *ᵥ z + q) := dotProduct_nonneg_of_nonneg hz hw
  have h2 : 0 ≤ u ⬝ᵥ v := dotProduct_nonneg_of_nonneg hu hv
  have h3 : 0 ≤ (z - u) ⬝ᵥ (M *ᵥ (z - u)) := hM (z - u)
  exact ⟨hz, hw, by linarith⟩

/-! ## Minimal-Support LCP Solution Circuits in the Homogenized Subspace -/

/-- Paired-slot embedding `(z, α) ↦ (z, M z + α q)` defining the homogenized LCP subspace
`W = {(z, M z + α q) : z ∈ K^N, α ∈ K}` (`quadratic.tex`, §6.2). -/
def lcpPair {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    ((Fin N → K) × K) →ₗ[K] (Fin N ⊕ Fin N → K) where
  toFun p := Sum.elim p.1 (M *ᵥ p.1 + p.2 • q)
  map_add' p₁ p₂ := by
    ext s
    cases s with
    | inl i => rfl
    | inr i =>
      simp [Matrix.mulVec_add, add_smul]
      ring
  map_smul' r p := by
    ext s
    cases s with
    | inl i => rfl
    | inr i =>
      simp [Matrix.mulVec_smul, mul_smul]
      ring

/-- Inclusion-minimal combined support among solutions of `MonotoneLCPSolution M q`. -/
def IsMinimalSupportMonotoneLCPSolution {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q z₀ : Fin N → K) : Prop :=
  MonotoneLCPSolution M q z₀ ∧
    ∀ z' : Fin N → K, MonotoneLCPSolution M q z' →
      Function.support (lcpPair (K := K) M q (z', 1)) ⊆
        Function.support (lcpPair (K := K) M q (z₀, 1)) →
      Function.support (lcpPair (K := K) M q (z', 1)) =
        Function.support (lcpPair (K := K) M q (z₀, 1))

omit [IsStrictOrderedRing K] in
/-- Every solvable LCP over an ordered field `K` admits an inclusion-minimal-support solution. -/
theorem exists_minimalSupport_monotoneLCP {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q : Fin N → K) (hsol : ∃ z, MonotoneLCPSolution M q z) :
    ∃ z₀, IsMinimalSupportMonotoneLCPSolution M q z₀ := by
  classical
  let suppCard (z : Fin N → K) : Nat :=
    (Finset.univ.filter fun s : Fin N ⊕ Fin N => lcpPair (K := K) M q (z, 1) s ≠ 0).card
  have hex : ∃ n : Nat, ∃ z : Fin N → K, MonotoneLCPSolution M q z ∧ suppCard z = n := by
    rcases hsol with ⟨z, hz⟩
    exact ⟨suppCard z, z, hz, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨z₀, hz₀, hcard₀⟩ := Nat.find_spec hex
  refine ⟨z₀, hz₀, fun z' hz' hsub => ?_⟩
  let S' := Finset.univ.filter fun s : Fin N ⊕ Fin N => lcpPair (K := K) M q (z', 1) s ≠ 0
  let S₀ := Finset.univ.filter fun s : Fin N ⊕ Fin N => lcpPair (K := K) M q (z₀, 1) s ≠ 0
  have hfin_sub : S' ⊆ S₀ := by
    intro s hs
    simp only [S', S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hsub hs
  have hmin : n₀ ≤ suppCard z' := Nat.find_min' hex ⟨z', hz', rfl⟩
  have hmin' : suppCard z₀ ≤ suppCard z' := by
    rw [hcard₀]
    exact hmin
  have hcard_eq : S'.card = S₀.card :=
    le_antisymm (Finset.card_le_card hfin_sub) hmin'
  have hfin_eq : S' = S₀ := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
  ext s
  have := Finset.ext_iff.mp hfin_eq s
  simpa [S', S₀, Function.mem_support] using this

/-- **Homogeneous Support Rigidity of Minimal-Support LCP Solutions (`quadratic.tex`, §6.2)**:
For a minimal-combined-support LCP solution `z₀`, no nonzero homogeneous vector `(d, M d)`
(`α = 0`) can have support contained in the combined support of `(z₀, M z₀ + q)`. -/
theorem minimalSupport_monotoneLCP_homogeneous_zero {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q z₀ : Fin N → K}
    (hmin : IsMinimalSupportMonotoneLCPSolution M q z₀)
    {d : Fin N → K}
    (hsupp : Function.support (lcpPair (K := K) M q (d, 0)) ⊆
      Function.support (lcpPair (K := K) M q (z₀, 1))) :
    d = 0 := by
  classical
  by_contra hd_ne
  have hex_i : ∃ i : Fin N, d i ≠ 0 := by
    by_contra hall
    exact hd_ne (funext fun i => Classical.not_not.mp fun hne => hall ⟨i, hne⟩)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hex_g : ∃ g : Fin N → K,
      Function.support (lcpPair (K := K) M q (g, 0)) ⊆
        Function.support (lcpPair (K := K) M q (z₀, 1)) ∧ 0 < g i₀ := by
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · refine ⟨-d, ?_, neg_pos.mpr hneg⟩
      have hmap : lcpPair (K := K) M q (-d, 0) = -lcpPair (K := K) M q (d, 0) := by
        have hp_neg : (-d, (0 : K)) = -(d, (0 : K)) := by ext <;> simp
        rw [hp_neg, LinearMap.map_neg]
      rw [hmap, Function.support_neg]
      exact hsupp
    · exact ⟨d, hsupp, hpos⟩
  obtain ⟨g, hgsupp, hgi₀⟩ := hex_g
  let y₀ := lcpPair (K := K) M q (z₀, 1)
  let δ := lcpPair (K := K) M q (g, 0)
  have hy₀_nonneg (s : Fin N ⊕ Fin N) : 0 ≤ y₀ s := by
    cases s with
    | inl i => exact hmin.1.1 i
    | inr i => simpa [y₀, lcpPair] using hmin.1.2.1 i
  let pos := Finset.univ.filter fun s : Fin N ⊕ Fin N => 0 < δ s
  have hpos_ne : pos.Nonempty :=
    ⟨.inl i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi₀⟩⟩
  obtain ⟨p, hp, hpmin⟩ := pos.exists_min_image (fun s => y₀ s / δ s) hpos_ne
  have hδp : 0 < δ p := (Finset.mem_filter.mp hp).2
  let a : K := y₀ p / δ p
  have ha_nonneg : 0 ≤ a := div_nonneg (hy₀_nonneg p) hδp.le
  let z' : Fin N → K := z₀ - a • g
  let y' := lcpPair (K := K) M q (z', 1)
  have hy'_eq : y' = y₀ - a • δ := by
    have hp_eq : (z', (1 : K)) = (z₀, (1 : K)) - a • (g, (0 : K)) := by
      ext <;> simp [z']
    dsimp [y', y₀, δ]
    rw [hp_eq, map_sub, map_smul]
  have hy'_nonneg (s : Fin N ⊕ Fin N) : 0 ≤ y' s := by
    rw [hy'_eq]
    change 0 ≤ y₀ s - a * δ s
    apply sub_nonneg.mpr
    by_cases hδs : 0 < δ s
    · exact (le_div_iff₀ hδs).mp (hpmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδs⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha_nonneg (le_of_not_gt hδs)).trans (hy₀_nonneg s)
  have hy'_supp : Function.support y' ⊆ Function.support y₀ := by
    intro s hs hy₀s
    apply hs
    rw [hy'_eq]
    have hδs : δ s = 0 := by
      by_contra hne
      exact hgsupp hne hy₀s
    simp [hy₀s, hδs]
  have hz'_sol : MonotoneLCPSolution M q z' := by
    rw [monotoneLCPSolution_iff_coordwise]
    have h0_coord := ((monotoneLCPSolution_iff_coordwise M q z₀).mp hmin.1).2.2
    refine ⟨fun i => hy'_nonneg (.inl i), fun i => by simpa [y', lcpPair] using hy'_nonneg (.inr i),
      fun i => ?_⟩
    rcases mul_eq_zero.mp (h0_coord i) with hzi | hwi
    · have : y' (.inl i) = 0 := by
        by_contra hne
        exact hy'_supp hne hzi
      have hzi' : z' i = 0 := this
      simp [hzi']
    · have hy₀r : y₀ (.inr i) = 0 := by simpa [y₀, lcpPair] using hwi
      have : y' (.inr i) = 0 := by
        by_contra hne
        exact hy'_supp hne hy₀r
      have hwi' : (M *ᵥ z' + q) i = 0 := by simpa [y', lcpPair] using this
      simp [hwi']
  have hsupp_eq := hmin.2 z' hz'_sol hy'_supp
  have hp_in₀ : p ∈ Function.support y₀ := hgsupp hδp.ne'
  have hp_not_in' : p ∉ Function.support y' := by
    rw [Function.mem_support, not_not, hy'_eq]
    change y₀ p - (y₀ p / δ p) * δ p = 0
    rw [div_mul_cancel₀ _ hδp.ne', sub_self]
  rw [← hsupp_eq] at hp_in₀
  exact hp_not_in' hp_in₀

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Whenever `q ≠ 0` and `α ≠ 0`, the homogenized LCP vector `(z, M z + α q)` is nonzero
(`quadratic.tex` §6.2 handles `q = 0` separately via `z = w = 0`). -/
theorem lcpPair_ne_zero_of_q_ne_zero {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    {q : Fin N → K} (hq : q ≠ 0) (z : Fin N → K) {α : K} (hα : α ≠ 0) :
    lcpPair (K := K) M q (z, α) ≠ 0 := by
  intro hzero
  have hz0 : z = 0 := funext fun i => by
    have := congrFun hzero (.inl i)
    simpa [lcpPair] using this
  apply hq
  funext i
  have hr := congrFun hzero (.inr i)
  rw [hz0] at hr
  have hmul : α * q i = 0 := by simpa [lcpPair] using hr
  exact (mul_eq_zero.mp hmul).resolve_left hα

/-- **Minimal-Support LCP Circuit Uniqueness (`quadratic.tex`, §6.2)**:
If `z₀` is a minimal-combined-support solution of `MonotoneLCPSolution M q`, then every `(z, α)`
whose homogenized image `lcpPair M q (z, α)` is supported inside `supp(z₀, M z₀ + q)` satisfies
`z = α • z₀` (and when `q ≠ 0`, `lcpPair M q (z₀, 1) ≠ 0` spans a nonzero 1-dimensional circuit
line on that support; see `minimalSupport_monotoneLCP_circuit_line`). -/
theorem minimalSupport_monotoneLCP_circuit_unique {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q z₀ : Fin N → K}
    (hmin : IsMinimalSupportMonotoneLCPSolution M q z₀)
    {z : Fin N → K} {α : K}
    (hsupp : Function.support (lcpPair (K := K) M q (z, α)) ⊆
      Function.support (lcpPair (K := K) M q (z₀, 1))) :
    z = α • z₀ := by
  have hdiff_supp :
      Function.support (lcpPair (K := K) M q (z - α • z₀, 0)) ⊆
        Function.support (lcpPair (K := K) M q (z₀, 1)) := by
    intro s hs hy₀s
    apply hs
    have hp_eq : (z - α • z₀, (0 : K)) = (z, α) - α • (z₀, (1 : K)) := by
      ext <;> simp
    rw [hp_eq, map_sub, map_smul]
    have hzs : lcpPair (K := K) M q (z, α) s = 0 := by
      by_contra hne
      exact hsupp hne hy₀s
    simp [hzs, hy₀s]
  have hd0 := minimalSupport_monotoneLCP_homogeneous_zero hmin hdiff_supp
  exact sub_eq_zero.mp hd0

/-- **Nonzero 1D Circuit Line for `q ≠ 0` (`quadratic.tex`, §6.2)**:
When `q ≠ 0` and `z₀` is a minimal-combined-support LCP solution, `lcpPair M q (z₀, 1)` is nonzero
and generates every vector `lcpPair M q (z, α)` supported inside `supp(z₀, M z₀ + q)`. -/
theorem minimalSupport_monotoneLCP_circuit_line {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} {q z₀ : Fin N → K} (hq : q ≠ 0)
    (hmin : IsMinimalSupportMonotoneLCPSolution M q z₀) :
    lcpPair (K := K) M q (z₀, 1) ≠ 0 ∧
      ∀ (z : Fin N → K) (α : K),
        Function.support (lcpPair (K := K) M q (z, α)) ⊆
          Function.support (lcpPair (K := K) M q (z₀, 1)) →
        z = α • z₀ ∧ lcpPair (K := K) M q (z, α) = α • lcpPair (K := K) M q (z₀, 1) := by
  refine ⟨lcpPair_ne_zero_of_q_ne_zero M hq z₀ one_ne_zero, fun z α hsupp => ?_⟩
  have hz : z = α • z₀ := minimalSupport_monotoneLCP_circuit_unique hmin hsupp
  refine ⟨hz, ?_⟩
  have hp : (z, α) = α • (z₀, (1 : K)) := by ext <;> simp [hz]
  rw [hp, map_smul]

/-! ## Mangasarian's Polyhedral Characterization of the Monotone LCP Solution Set -/

/-- **Mangasarian's Three-Term Complementarity Gap Decomposition (`quadratic.tex`, §6.2)**:
Whenever `z_*ᵀ (M z_* + q) = 0`, for every `z : Fin N → K`,
`zᵀ (M z + q) = zᵀ (M z_* + q) + z_*ᵀ (M z + q) + (z - z_*)ᵀ M (z - z_*)`. -/
theorem mangasarian_monotoneLCP_gap_decomp {N : Nat} (M : Matrix (Fin N) (Fin N) K)
    (q zStar z : Fin N → K) (hStar : zStar ⬝ᵥ (M *ᵥ zStar + q) = 0) :
    z ⬝ᵥ (M *ᵥ z + q) =
      z ⬝ᵥ (M *ᵥ zStar + q) + zStar ⬝ᵥ (M *ᵥ z + q) +
        (z - zStar) ⬝ᵥ (M *ᵥ (z - zStar)) := by
  have hquad : (z - zStar) ⬝ᵥ (M *ᵥ (z - zStar)) =
      z ⬝ᵥ (M *ᵥ z) - z ⬝ᵥ (M *ᵥ zStar) - zStar ⬝ᵥ (M *ᵥ z) + zStar ⬝ᵥ (M *ᵥ zStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  rw [hquad, dotProduct_add, dotProduct_add, dotProduct_add]
  rw [dotProduct_add] at hStar
  linarith

/-- **Mangasarian's Exact Polyhedral Characterization (`quadratic.tex`, §6.2)**:
Given any one solution `zStar` of a monotone LCP `(M, q)`, a vector `z` solves the monotone LCP
if and only if it satisfies the purely **linear** system
`0 ≤ z ∧ 0 ≤ M z + q ∧ zᵀ (M zStar + q) = 0 ∧ zStarᵀ (M z + q) = 0 ∧ (M + Mᵀ)(z - zStar) = 0`. -/
theorem mangasarian_monotoneLCP_polyhedral_iff {N : Nat} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsMonotoneMatrix M) {q zStar : Fin N → K} (hStar : MonotoneLCPSolution M q zStar)
    (z : Fin N → K) :
    MonotoneLCPSolution M q z ↔
      0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧
        z ⬝ᵥ (M *ᵥ zStar + q) = 0 ∧
        zStar ⬝ᵥ (M *ᵥ z + q) = 0 ∧
        (M + M.transpose) *ᵥ (z - zStar) = 0 := by
  rcases hStar with ⟨hzStar, hwStar, hgapStar⟩
  constructor
  · rintro ⟨hz, hw, hgap⟩
    have hdecomp := mangasarian_monotoneLCP_gap_decomp M q zStar z hgapStar
    have h1 : 0 ≤ z ⬝ᵥ (M *ᵥ zStar + q) := dotProduct_nonneg_of_nonneg hz hwStar
    have h2 : 0 ≤ zStar ⬝ᵥ (M *ᵥ z + q) := dotProduct_nonneg_of_nonneg hzStar hw
    have h3 : 0 ≤ (z - zStar) ⬝ᵥ (M *ᵥ (z - zStar)) := hM (z - zStar)
    have hq0 : (z - zStar) ⬝ᵥ (M *ᵥ (z - zStar)) = 0 := by linarith
    refine ⟨hz, hw, by linarith, by linarith,
      (monotone_quadForm_eq_zero_iff hM (z - zStar)).mp hq0⟩
  · rintro ⟨hz, hw, h1, h2, hker⟩
    refine ⟨hz, hw, ?_⟩
    rw [mangasarian_monotoneLCP_gap_decomp M q zStar z hgapStar, h1, h2,
      (monotone_quadForm_eq_zero_iff hM (z - zStar)).mpr hker]
    ring

/-- Convexity of the solution set of any monotone LCP (enabling maximum-support averaging). -/
theorem monotoneLCPSolution_convex_comb {N : Nat} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsMonotoneMatrix M) {q z₁ z₂ : Fin N → K}
    (hz₁ : MonotoneLCPSolution M q z₁) (hz₂ : MonotoneLCPSolution M q z₂)
    {t s : K} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    MonotoneLCPSolution M q (t • z₁ + s • z₂) := by
  have hz₁0 := hz₁.1
  have hw₁0 := hz₁.2.1
  have hgap₁ := hz₁.2.2
  rw [mangasarian_monotoneLCP_polyhedral_iff hM hz₁] at hz₂ ⊢
  rcases hz₂ with ⟨hz₂0, hw₂0, h2a, h2b, h2c⟩
  have hw_comb : M *ᵥ (t • z₁ + s • z₂) + q = t • (M *ᵥ z₁ + q) + s • (M *ᵥ z₂ + q) := by
    have hs' : s = 1 - t := by linarith
    subst hs'
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun i => add_nonneg (mul_nonneg ht (hz₁0 i)) (mul_nonneg hs (hz₂0 i)), ?_, ?_, ?_, ?_⟩
  · rw [hw_comb]
    exact fun i => add_nonneg (mul_nonneg ht (hw₁0 i)) (mul_nonneg hs (hw₂0 i))
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hgap₁, h2a]
    simp
  · rw [hw_comb, dotProduct_add, dotProduct_smul, dotProduct_smul, hgap₁, h2b]
    simp
  · have hdiff : (t • z₁ + s • z₂) - z₁ = s • (z₂ - z₁) := by
      have ht' : t = 1 - s := by linarith
      subst ht'
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, Matrix.mulVec_smul, h2c, smul_zero]

end OrderedField

end TruthMines.StronglyPolynomialConvexOptimization
