module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants.ChainComplex
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants.SpectralBound

/-!
# Lück's approximation theorem

For a discrete group `Γ`, a residual chain `Γ = Γ_0 ⊇ Γ_1 ⊇ ⋯` of finite-index normal subgroups
with `⋂ k, Γ_k = {1}` (`IsResidualChain`), and any matrix `A ∈ M_{m × n}(ℤ[Γ])`:

* `A` induces a bounded `Γ`-equivariant operator `matrixToL2 A : ℓ²(Γ)^n →L[ℂ] ℓ²(Γ)^m` and
  finite-quotient operators `matrixToL2 (quotientMatrix (N k) A) : ℓ²(Γ/Γ_k)^n →L[ℂ] ℓ²(Γ/Γ_k)^m`.
* **Exact polynomial trace convergence** (`eventually_matrixTrace_aeval_eq`,
  `tendsto_matrixTrace_aeval`): for every polynomial `p : ℂ[X]`,
  `tr_{L(Γ/Γ_k)}(p(A_k^* A_k)) = tr_{L(Γ)}(p(A^* A))` for all sufficiently large `k`.
* **Uniform spectral density bound** (`luck_spectral_density_bound`): for any `ε ∈ (0, 1)`, the
  normalized count of eigenvalues of `A_k^* A_k` in `(0, ε]` is uniformly bounded by
  `n · log K / (-log ε)`.
* **Lück's Approximation Theorem for matrices over `ℤ[Γ]`** (`luck_approximation_matrix`,
  Lück 1994 Theorem 2.3 / *L²-Invariants* Theorem 13.3):
  `dim_ℂ ker(A_k) / [Γ : Γ_k] → dim_{L(Γ)}(ker A^{(2)})`, proving both Kazhdan's upper bound
  (`luck_approximation_limsup`) and Lück's sharp lower bound (`luck_approximation_liminf`).
* **Lück's Approximation Theorem for `L²`-Betti numbers** (`luck_approximation_l2Betti`,
  Lück 1994 Theorem 0.1): for any free finite-type `ℤ[Γ]`-chain complex `C`,
  `dim_ℂ H_p(C ⊗_{ℤ[Γ]} ℂ[Γ/Γ_k]) / [Γ : Γ_k] → b_p^{(2)}(C; Γ)`.
* **Concrete witnesses** for `Γ = Multiplicative ℤ` with the descending chain `Γ_k = 2^k ℤ`:
  `A = (1 - t)` (limit `0`), rectangular `A = (1 - t, 0)` (limit `1`), and the circle chain
  complex `0 → ℤ[ℤ] --(1-t)--> ℤ[ℤ] → 0` (`b_0^{(2)} = b_1^{(2)} = 0` with explicit ratio
  `1 / 2^k → 0`).

## Proof outline

Setting `P = A^* A`, `P_k = A_k^* A_k`, and choosing a uniform bound `K ≥ max(1, ‖A‖²)`, the
polynomials `q_r(t) = (1 - t / K)^r` suffice for both bounds without continuous functional calculus
or Weierstrass approximation:

1. On `ℓ²(Γ)^n`, `Q = 1 - P / K` is a self-adjoint contraction whose powers `Q^r` converge
   strongly to the orthogonal projection onto `ker A`, with `r ↦ tr_{L(Γ)}(Q^r)` antitone and
   converging to `dim_{L(Γ)}(ker A)`.
2. For each `k`, `P_k` is represented in the standard orthonormal basis by a PSD integer matrix
   `intGramMatrix (quotientMatrix (N k) A)`, so `SpectralBound.sum_one_sub_div_pow_bounds`
   sandwiches `tr_{L(Γ/Γ_k)}(Q_k^r)` between `dim_ℂ ker(A_k) / [Γ : Γ_k]` and
   `dim_ℂ ker(A_k) / [Γ : Γ_k] + n · (log K / (-log ε) + (1 - ε / K)^r)`.
3. Exact eventual equality `tr_{L(Γ/Γ_k)}(Q_k^r) = tr_{L(Γ)}(Q^r)` yields both bounds immediately.

## References

* W. Lück, *Approximating `L²`-invariants by their finite-dimensional analogues*, GAFA 4 (1994),
  455–481, Theorems 0.1 & 2.3.
* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Theorem 13.3.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants

open TruthMines.Core.OperatorTheory.OperatorAlgebras

section GroupRingAction

variable {Γ : Type*} [Group Γ]

/-! ### Group ring involution and regular representation -/

/-- The canonical involution `∑ c_g g ↦ ∑ c_g g⁻¹` on `ℤ[Γ]`. -/
def groupRingStar (a : MonoidAlgebra ℤ Γ) : MonoidAlgebra ℤ Γ :=
  MonoidAlgebra.mapDomain (·⁻¹) a

theorem groupRingStar_single (g : Γ) (c : ℤ) :
    groupRingStar (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  simp [groupRingStar, MonoidAlgebra.mapDomain_single]

theorem groupRingStar_add (a b : MonoidAlgebra ℤ Γ) :
    groupRingStar (a + b) = groupRingStar a + groupRingStar b :=
  MonoidAlgebra.mapDomain_add _ a b

theorem groupRingStar_zero : groupRingStar (0 : MonoidAlgebra ℤ Γ) = 0 :=
  MonoidAlgebra.mapDomain_zero _

theorem groupRingStar_mul (a b : MonoidAlgebra ℤ Γ) :
    groupRingStar (a * b) = groupRingStar b * groupRingStar a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, groupRingStar_zero, mul_zero]
  | add u v hu hv =>
    rw [add_mul, groupRingStar_add, hu, hv, groupRingStar_add, mul_add]
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, groupRingStar_zero, zero_mul]
    | add u v hu hv =>
      rw [mul_add, groupRingStar_add, hu, hv, groupRingStar_add, add_mul]
    | single h d =>
      rw [MonoidAlgebra.single_mul_single, groupRingStar_single, groupRingStar_single,
        groupRingStar_single, MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm c d]

/-- The `ℓ¹` norm `∑_{g ∈ supp(a)} |a_g|` of an element of `ℤ[Γ]`. -/
def intGroupRingL1 (a : MonoidAlgebra ℤ Γ) : ℝ :=
  ∑ g ∈ a.coeff.support, |(a.coeff g : ℝ)|

omit [Group Γ] in
theorem intGroupRingL1_nonneg (a : MonoidAlgebra ℤ Γ) : 0 ≤ intGroupRingL1 a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem intGroupRingL1_zero : intGroupRingL1 (0 : MonoidAlgebra ℤ Γ) = 0 := by
  simp [intGroupRingL1]

omit [Group Γ] in
theorem intGroupRingL1_single (g : Γ) (c : ℤ) :
    intGroupRingL1 (MonoidAlgebra.single g c) = |(c : ℝ)| := by
  by_cases hc : c = 0
  · subst hc; simp [intGroupRingL1]
  · simp [intGroupRingL1, MonoidAlgebra.coeff_single, Finsupp.support_single, hc]

theorem intGroupRingL1_add_le (a b : MonoidAlgebra ℤ Γ) :
    intGroupRingL1 (a + b) ≤ intGroupRingL1 a + intGroupRingL1 b := by
  classical
  have hsub : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support :=
    Finsupp.support_add
  calc intGroupRingL1 (a + b)
      ≤ ∑ g ∈ a.coeff.support ∪ b.coeff.support, |((a + b).coeff g : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ ≤ ∑ g ∈ a.coeff.support ∪ b.coeff.support, (|(a.coeff g : ℝ)| + |(b.coeff g : ℝ)|) := by
        refine Finset.sum_le_sum fun g _ => ?_
        have hcg : ((a + b).coeff g : ℝ) = (a.coeff g : ℝ) + (b.coeff g : ℝ) := by
          simp
        rw [hcg]
        exact abs_add_le _ _
    _ = (∑ g ∈ a.coeff.support ∪ b.coeff.support, |(a.coeff g : ℝ)|) +
        (∑ g ∈ a.coeff.support ∪ b.coeff.support, |(b.coeff g : ℝ)|) := Finset.sum_add_distrib
    _ = intGroupRingL1 a + intGroupRingL1 b := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun g _ hg => by
            have : a.coeff g = 0 := Finsupp.notMem_support_iff.mp hg
            simp [this]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun g _ hg => by
            have : b.coeff g = 0 := Finsupp.notMem_support_iff.mp hg
            simp [this]).symm

omit [Group Γ] in
private lemma mapDomain_coeff_apply {H : Type*} [Group H] [DecidableEq H]
    (f : Γ → H) (a : MonoidAlgebra ℤ Γ) (h : H) :
    (MonoidAlgebra.mapDomain f a).coeff h =
      ∑ g ∈ a.coeff.support.filter (fun g => f g = h), a.coeff g := by
  classical
  change (Finsupp.mapDomain f a.coeff) h = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.single_apply]

theorem intGroupRingL1_mapDomain_le {H : Type*} [Group H] (f : Γ →* H)
    (a : MonoidAlgebra ℤ Γ) :
    intGroupRingL1 (MonoidAlgebra.mapDomainRingHom ℤ f a) ≤ intGroupRingL1 a := by
  classical
  have hsupp : (MonoidAlgebra.mapDomainRingHom ℤ f a).coeff.support ⊆
      a.coeff.support.image f := Finsupp.mapDomain_support
  have hcoeff : ∀ h : H,
      (MonoidAlgebra.mapDomainRingHom ℤ f a).coeff h =
        ∑ g ∈ a.coeff.support.filter (fun g => f g = h), a.coeff g :=
    fun h => mapDomain_coeff_apply f a h
  calc intGroupRingL1 (MonoidAlgebra.mapDomainRingHom ℤ f a)
      ≤ ∑ h ∈ a.coeff.support.image f,
          |((MonoidAlgebra.mapDomainRingHom ℤ f a).coeff h : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => abs_nonneg _
    _ ≤ ∑ h ∈ a.coeff.support.image f,
          ∑ g ∈ a.coeff.support.filter (fun g => f g = h), |(a.coeff g : ℝ)| := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [hcoeff h, Int.cast_sum]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ g ∈ a.coeff.support, |(a.coeff g : ℝ)| := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := a.coeff.support)
          (t := a.coeff.support.image f) (g := f)
          (fun x hx => Finset.mem_image_of_mem f hx)]

/-- The left regular representation of `ℂ[Γ]` as bounded operators on `ℓ²(Γ)`. -/
def complexGroupRingToL2 : MonoidAlgebra ℂ Γ →ₐ[ℂ]
    (lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :=
  MonoidAlgebra.lift ℂ _ Γ
    { toFun := leftTranslation
      map_one' := leftTranslation_one
      map_mul' := leftTranslation_mul }

theorem complexGroupRingToL2_single (g : Γ) (c : ℂ) :
    complexGroupRingToL2 (MonoidAlgebra.single g c) = c • leftTranslation g := by
  simp [complexGroupRingToL2]

/-- The left regular representation of `ℤ[Γ]` as bounded operators on `ℓ²(Γ)`. -/
def intGroupRingToL2 : MonoidAlgebra ℤ Γ →+*
    (lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :=
  complexGroupRingToL2.toRingHom.comp (MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℂ))

theorem intGroupRingToL2_single (g : Γ) (c : ℤ) :
    intGroupRingToL2 (MonoidAlgebra.single g c) = (c : ℂ) • leftTranslation g := by
  simp [intGroupRingToL2, complexGroupRingToL2_single, MonoidAlgebra.mapRingHom]

theorem intGroupRingToL2_mem (a : MonoidAlgebra ℤ Γ) :
    intGroupRingToL2 a ∈ groupVonNeumann Γ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | single g c =>
    rw [intGroupRingToL2_single]
    exact (groupVonNeumann Γ).toStarSubalgebra.smul_mem
      (leftTranslation_mem_groupVonNeumann g) (c : ℂ)

theorem intGroupRingToL2_adjoint (a : MonoidAlgebra ℤ Γ) :
    (intGroupRingToL2 a).adjoint = intGroupRingToL2 (groupRingStar a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, groupRingStar_zero, map_zero]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, groupRingStar_add, map_add]
  | single g c =>
    rw [intGroupRingToL2_single, groupRingStar_single, intGroupRingToL2_single,
      ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_leftTranslation]
    simp

theorem intGroupRingToL2_apply_pointMass (a : MonoidAlgebra ℤ Γ) (h k : Γ) :
    intGroupRingToL2 a (pointMass h) k = (a.coeff (k * h⁻¹) : ℂ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add]
    change (intGroupRingToL2 u (pointMass h) + intGroupRingToL2 v (pointMass h)) k =
      ((u + v).coeff (k * h⁻¹) : ℂ)
    rw [lp.coeFn_add, Pi.add_apply, hu, hv]
    simp
  | single g c =>
    classical
    rw [intGroupRingToL2_single]
    change (c : ℂ) * leftTranslation g (pointMass h) k =
      ((MonoidAlgebra.single g c).coeff (k * h⁻¹) : ℂ)
    rw [leftTranslation_pointMass, pointMass_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hiff : k = g * h ↔ g = k * h⁻¹ := by
      constructor
      · intro heq; rw [heq, mul_inv_cancel_right]
      · intro heq; rw [heq, inv_mul_cancel_right]
    by_cases hgh : k = g * h
    · rw [ite_eq_left hgh, ite_eq_left (hiff.mp hgh), mul_one]
    · rw [ite_eq_right hgh, ite_eq_right (mt hiff.mpr hgh), mul_zero, Int.cast_zero]

theorem groupTrace_intGroupRingToL2 (a : MonoidAlgebra ℤ Γ) :
    groupTrace (intGroupRingToL2 a) = (a.coeff 1 : ℂ) := by
  rw [groupTrace_eq_apply, intGroupRingToL2_apply_pointMass, inv_one, mul_one]

theorem norm_intGroupRingToL2_le (a : MonoidAlgebra ℤ Γ) :
    ‖intGroupRingToL2 a‖ ≤ intGroupRingL1 a := by
  classical
  have heq : intGroupRingToL2 a =
      ∑ g ∈ a.coeff.support, (a.coeff g : ℂ) • leftTranslation g := by
    have ha : a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g) := by
      apply MonoidAlgebra.coeff_injective
      ext k
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      change a.coeff k = ∑ g ∈ a.coeff.support, (Finsupp.single g (a.coeff g)) k
      by_cases hk : k ∈ a.coeff.support
      · rw [Finset.sum_eq_single k]
        · simp
        · intro g _ hg; simp [hg]
        · intro h; exact absurd hk h
      · rw [Finsupp.notMem_support_iff.mp hk]
        symm
        exact Finset.sum_eq_zero fun g hg => by
          have hne : g ≠ k := fun heq => hk (heq ▸ hg)
          simp [hne]
    conv_lhs => rw [ha]
    rw [map_sum]
    exact Finset.sum_congr rfl fun g _ => intGroupRingToL2_single g (a.coeff g)
  rw [heq]
  calc ‖∑ g ∈ a.coeff.support, (a.coeff g : ℂ) • leftTranslation g‖
      ≤ ∑ g ∈ a.coeff.support, ‖(a.coeff g : ℂ) • leftTranslation g‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ a.coeff.support, |(a.coeff g : ℝ)| := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [norm_smul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        have hnorm : ‖leftTranslation g‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
          change ‖l2Reindex (Equiv.mulLeft g⁻¹) f‖ ≤ 1 * ‖f‖
          rw [one_mul, LinearIsometryEquiv.norm_map]
        exact mul_le_of_le_one_right (abs_nonneg _) hnorm

/-! ### Matrices over `ℤ[Γ]` acting on `ℓ²(Γ)^n` -/

/-- The conjugate transpose of a matrix over `ℤ[Γ]` using `groupRingStar`. -/
def groupMatrixStar {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    Matrix (Fin n) (Fin m) (MonoidAlgebra ℤ Γ) :=
  Matrix.of fun i j => groupRingStar (A j i)

/-- The Gram matrix `A^* A ∈ M_n(ℤ[Γ])`. -/
def groupMatrixGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ) :=
  groupMatrixStar A * A

/-- The bounded `Γ`-equivariant operator `A^{(2)} : ℓ²(Γ)^n →L[ℂ] ℓ²(Γ)^m` induced by a matrix
`A ∈ M_{m × n}(ℤ[Γ])` via left multiplication. -/
def matrixToL2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    l2Vec Γ n →L[ℂ] l2Vec Γ m :=
  ∑ i : Fin m, ∑ j : Fin n, coordIncl m i ∘L intGroupRingToL2 (A i j) ∘L coordProj n j

theorem entryCLM_matrixToL2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ))
    (i : Fin m) (j : Fin n) :
    entryCLM i j (matrixToL2 A) = intGroupRingToL2 (A i j) := by
  ext f g
  simp only [entryCLM_apply, matrixToL2, sum_apply, ContinuousLinearMap.comp_apply,
    coordProj_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj'.symm]
    · simp
  · intro i' _ hi'
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j' _ => by simp [hi'.symm]
  · simp

theorem matrixToL2_isGammaEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    IsGammaEquiv (matrixToL2 A) := by
  rw [isGammaEquiv_iff_entries_mem]
  intro i j
  rw [entryCLM_matrixToL2]
  exact intGroupRingToL2_mem (A i j)

theorem matrixToL2_zero {m n : ℕ} :
    matrixToL2 (0 : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) = 0 := by
  rw [← entryCLM_eq_zero_iff]
  intro i j
  simp [entryCLM_matrixToL2]

theorem matrixToL2_one {n : ℕ} :
    matrixToL2 (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) = 1 := by
  have h : matrixToL2 (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) - 1 = 0 := by
    rw [← entryCLM_eq_zero_iff]
    intro i j
    have he : entryCLM i j (matrixToL2 (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) - 1) =
        entryCLM i j (matrixToL2 (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ))) -
          entryCLM i j 1 := by
      ext f g; simp [entryCLM_apply]
    rw [he, entryCLM_matrixToL2]
    by_cases hij : i = j
    · subst hij
      ext f g
      simp [entryCLM_apply]
    · ext f g
      simp [entryCLM_apply, hij]
  exact sub_eq_zero.mp h

theorem matrixToL2_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    matrixToL2 (A + B) = matrixToL2 A + matrixToL2 B := by
  have h : matrixToL2 (A + B) - (matrixToL2 A + matrixToL2 B) = 0 := by
    rw [← entryCLM_eq_zero_iff]
    intro i j
    have hsub : entryCLM i j (matrixToL2 (A + B) - (matrixToL2 A + matrixToL2 B)) =
        entryCLM i j (matrixToL2 (A + B)) -
          (entryCLM i j (matrixToL2 A) + entryCLM i j (matrixToL2 B)) := by
      ext f g; simp [entryCLM_apply]
    rw [hsub, entryCLM_matrixToL2, entryCLM_matrixToL2, entryCLM_matrixToL2,
      Matrix.add_apply, map_add, sub_self]
  exact sub_eq_zero.mp h

theorem matrixToL2_mul {k m n : ℕ} (A : Matrix (Fin k) (Fin m) (MonoidAlgebra ℤ Γ))
    (B : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    matrixToL2 (A * B) = matrixToL2 A ∘L matrixToL2 B := by
  have h : matrixToL2 (A * B) - matrixToL2 A ∘L matrixToL2 B = 0 := by
    rw [← entryCLM_eq_zero_iff]
    intro i j
    have hsub : entryCLM i j (matrixToL2 (A * B) - matrixToL2 A ∘L matrixToL2 B) =
        entryCLM i j (matrixToL2 (A * B)) - entryCLM i j (matrixToL2 A ∘L matrixToL2 B) := by
      ext f g; simp [entryCLM_apply]
    rw [hsub, entryCLM_matrixToL2, entryCLM_comp, Matrix.mul_apply, map_sum]
    simp_rw [entryCLM_matrixToL2, map_mul]
    exact sub_self _
  exact sub_eq_zero.mp h

theorem matrixToL2_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) (r : ℕ) :
    matrixToL2 (B ^ r) = (matrixToL2 B) ^ r := by
  induction r with
  | zero => exact matrixToL2_one
  | succ r ih =>
    rw [pow_succ, pow_succ, matrixToL2_mul, ih]
    rfl

theorem matrixToL2_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    (matrixToL2 A).adjoint = matrixToL2 (groupMatrixStar A) := by
  have h : (matrixToL2 A).adjoint - matrixToL2 (groupMatrixStar A) = 0 := by
    rw [← entryCLM_eq_zero_iff]
    intro i j
    have hsub : entryCLM i j ((matrixToL2 A).adjoint - matrixToL2 (groupMatrixStar A)) =
        entryCLM i j (matrixToL2 A).adjoint - entryCLM i j (matrixToL2 (groupMatrixStar A)) := by
      ext f g; simp [entryCLM_apply]
    rw [hsub, entryCLM_star, entryCLM_matrixToL2, entryCLM_matrixToL2,
      ContinuousLinearMap.star_eq_adjoint, intGroupRingToL2_adjoint]
    exact sub_self _
  exact sub_eq_zero.mp h

theorem matrixToL2_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    matrixToL2 (groupMatrixGram A) = (matrixToL2 A).adjoint ∘L matrixToL2 A := by
  rw [groupMatrixGram, matrixToL2_mul, matrixToL2_adjoint]

theorem matrixTrace_matrixToL2 {n : ℕ} (B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) :
    matrixTrace n (matrixToL2 B) = ∑ i : Fin n, ((B i i).coeff 1 : ℝ) := by
  simp [matrixTrace, entryCLM_matrixToL2, groupTrace_intGroupRingToL2]

/-- Elementary `ℓ¹` norm bound on `matrixToL2 A`. -/
def matrixNormBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, intGroupRingL1 (A i j)

omit [Group Γ] in
theorem matrixNormBound_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    0 ≤ matrixNormBound A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => intGroupRingL1_nonneg _

theorem norm_matrixToL2_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    ‖matrixToL2 A‖ ≤ matrixNormBound A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (matrixNormBound_nonneg A) fun x => ?_
  calc ‖matrixToL2 A x‖
      = ‖∑ i : Fin m, ∑ j : Fin n, coordIncl m i (intGroupRingToL2 (A i j) (x j))‖ := by
        simp [matrixToL2, sum_apply, ContinuousLinearMap.comp_apply]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖coordIncl m i (intGroupRingToL2 (A i j) (x j))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, intGroupRingL1 (A i j) * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hinc : ‖coordIncl m i (intGroupRingToL2 (A i j) (x j))‖ =
            ‖intGroupRingToL2 (A i j) (x j)‖ := by
          have hsq : ‖coordIncl m i (intGroupRingToL2 (A i j) (x j))‖ ^ 2 =
              ‖intGroupRingToL2 (A i j) (x j)‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
            · simp
            · intro i' _ hi'; simp [hi'.symm]
            · simp
          nlinarith [norm_nonneg (coordIncl m i (intGroupRingToL2 (A i j) (x j))),
            norm_nonneg (intGroupRingToL2 (A i j) (x j))]
        rw [hinc]
        calc ‖intGroupRingToL2 (A i j) (x j)‖
            ≤ ‖intGroupRingToL2 (A i j)‖ * ‖x j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ intGroupRingL1 (A i j) * ‖x‖ :=
              mul_le_mul (norm_intGroupRingToL2_le _) (PiLp.norm_apply_le x j)
                (norm_nonneg _) (intGroupRingL1_nonneg _)
    _ = matrixNormBound A * ‖x‖ := by
        simp [matrixNormBound, Finset.sum_mul]

/-- The uniform squared operator-norm bound `K = (matrixNormBound A)^2 + 1 ≥ 1`. -/
def uniformSpectralBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) : ℝ :=
  matrixNormBound A ^ 2 + 1

omit [Group Γ] in
theorem one_le_uniformSpectralBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    1 ≤ uniformSpectralBound A := by
  dsimp [uniformSpectralBound]
  nlinarith [sq_nonneg (matrixNormBound A)]

theorem norm_matrixToL2_sq_le_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    ‖matrixToL2 A‖ ^ 2 ≤ uniformSpectralBound A := by
  have h := norm_matrixToL2_le A
  dsimp [uniformSpectralBound]
  nlinarith [norm_nonneg (matrixToL2 A)]

/-! ### Residual chains and exact polynomial trace convergence -/

/-- A descending residual chain of finite-index normal subgroups of `Γ`. -/
structure IsResidualChain (N : ℕ → Subgroup Γ) : Prop where
  normal : ∀ k, (N k).Normal
  finite_quotient : ∀ k, Finite (Γ ⧸ N k)
  antitone : Antitone N
  iInter_eq_bot : ⋂ k, (N k : Set Γ) = {1}

theorem IsResidualChain.eventually_not_mem {N : ℕ → Subgroup Γ} (hN : IsResidualChain N)
    {g : Γ} (hg : g ≠ 1) : ∀ᶠ k in atTop, g ∉ N k := by
  have hnot : g ∉ ⋂ k, (N k : Set Γ) := by
    rw [hN.iInter_eq_bot]
    exact hg
  simp only [Set.mem_iInter, SetLike.mem_coe, not_forall] at hnot
  obtain ⟨K, hK⟩ := hnot
  exact Filter.eventually_atTop.mpr ⟨K, fun k hk hmem => hK (hN.antitone hk hmem)⟩

/-- Image of a matrix over `ℤ[Γ]` in `ℤ[Γ / N]`. -/
def quotientMatrix (N : Subgroup Γ) [N.Normal] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ (Γ ⧸ N)) :=
  A.map (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N))

theorem quotientMatrix_mul (N : Subgroup Γ) [N.Normal] {k m n : ℕ}
    (A : Matrix (Fin k) (Fin m) (MonoidAlgebra ℤ Γ))
    (B : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    quotientMatrix N (A * B) = quotientMatrix N A * quotientMatrix N B := by
  ext i j
  simp [quotientMatrix, Matrix.mul_apply, map_sum, map_mul]

theorem quotientMatrix_one (N : Subgroup Γ) [N.Normal] {n : ℕ} :
    quotientMatrix N (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) = 1 := by
  funext i j
  by_cases hij : i = j
  · subst hij
    rw [quotientMatrix, Matrix.map_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · simp [quotientMatrix, hij]

theorem quotientMatrix_pow (N : Subgroup Γ) [N.Normal] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) (r : ℕ) :
    quotientMatrix N (B ^ r) = (quotientMatrix N B) ^ r := by
  induction r with
  | zero => exact quotientMatrix_one N
  | succ r ih => rw [pow_succ, pow_succ, quotientMatrix_mul, ih]

theorem quotientMatrix_gram (N : Subgroup Γ) [N.Normal] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    quotientMatrix N (groupMatrixGram A) = groupMatrixGram (quotientMatrix N A) := by
  have hstar : ∀ a : MonoidAlgebra ℤ Γ,
      MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N) (groupRingStar a) =
        groupRingStar (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N) a) := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [groupRingStar_zero]
    | add u v hu hv => rw [groupRingStar_add, map_add, hu, hv, map_add, groupRingStar_add]
    | single g c =>
      rw [groupRingStar_single]
      simp [MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.mapDomain_single, groupRingStar_single]
  ext i j
  simp [quotientMatrix, groupMatrixGram, groupMatrixStar, Matrix.mul_apply, map_sum, map_mul,
    hstar]

theorem norm_quotient_sq_le_bound (N : Subgroup Γ) [N.Normal] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    ‖matrixToL2 (quotientMatrix N A)‖ ^ 2 ≤ uniformSpectralBound A := by
  have hle : matrixNormBound (quotientMatrix N A) ≤ matrixNormBound A :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      intGroupRingL1_mapDomain_le (QuotientGroup.mk' N) (A i j)
  have hnorm : ‖matrixToL2 (quotientMatrix N A)‖ ≤ matrixNormBound A :=
    (norm_matrixToL2_le _).trans hle
  dsimp [uniformSpectralBound]
  nlinarith [norm_nonneg (matrixToL2 (quotientMatrix N A))]

private lemma eventually_coeff_one_quotient_eq {N : ℕ → Subgroup Γ} (hN : IsResidualChain N)
    (a : MonoidAlgebra ℤ Γ) :
    ∀ᶠ k in atTop,
      letI := hN.normal k
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (N k)) a).coeff 1 = a.coeff 1 := by
  classical
  have hall : ∀ᶠ k in atTop, ∀ g ∈ a.coeff.support.erase 1, g ∉ N k := by
    rw [Filter.eventually_all_finset]
    intro g hg
    exact hN.eventually_not_mem (Finset.ne_of_mem_erase hg)
  filter_upwards [hall] with k hk
  let := hN.normal k
  rw [show (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (N k)) a).coeff 1 =
      ∑ g ∈ a.coeff.support.filter (fun g => QuotientGroup.mk' (N k) g = 1), a.coeff g from
    mapDomain_coeff_apply (QuotientGroup.mk' (N k)) a 1]
  have hfilt : a.coeff.support.filter (fun g => QuotientGroup.mk' (N k) g = 1) ⊆ {1} := by
    intro g hg
    have ⟨hgs, hg1⟩ := Finset.mem_filter.mp hg
    have hgN : g ∈ N k := (QuotientGroup.eq_one_iff g).mp hg1
    by_contra hne
    exact hk g (Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hne, hgs⟩) hgN
  by_cases h1 : (1 : Γ) ∈ a.coeff.support
  · have heq : a.coeff.support.filter (fun g => QuotientGroup.mk' (N k) g = 1) = {1} :=
      Finset.Subset.antisymm hfilt (by
        intro g hg
        rw [Finset.mem_singleton.mp hg]
        exact Finset.mem_filter.mpr ⟨h1, map_one _⟩)
    rw [heq, Finset.sum_singleton]
  · have heq : a.coeff.support.filter (fun g => QuotientGroup.mk' (N k) g = 1) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun g hg => by
        have h1eq : g = 1 := Finset.mem_singleton.mp (hfilt hg)
        subst h1eq
        exact h1 (Finset.mem_filter.mp hg).1
    rw [heq, Finset.sum_empty]
    exact (Finsupp.notMem_support_iff.mp h1).symm

/-- **Exact eventual equality of monomial traces.** -/
theorem eventually_matrixTrace_pow_eq {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ)) (r : ℕ) :
    ∀ᶠ k in atTop,
      letI := hN.normal k
      matrixTrace n ((matrixToL2 (quotientMatrix (N k) B)) ^ r) =
        matrixTrace n ((matrixToL2 B) ^ r) := by
  have hall : ∀ᶠ k in atTop, ∀ i : Fin n,
      letI := hN.normal k
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (N k)) ((B ^ r) i i)).coeff 1 =
        ((B ^ r) i i).coeff 1 := by
    rw [Filter.eventually_all]
    intro i
    exact eventually_coeff_one_quotient_eq hN ((B ^ r) i i)
  filter_upwards [hall] with k hk
  let := hN.normal k
  rw [← matrixToL2_pow, ← quotientMatrix_pow, ← matrixToL2_pow,
    matrixTrace_matrixToL2, matrixTrace_matrixToL2]
  exact Finset.sum_congr rfl fun i _ => congrArg (Int.cast : ℤ → ℝ) (hk i)

private lemma sum_groupTrace_add {G : Type*} [Group G] {n : ℕ}
    (S T : l2Vec G n →L[ℂ] l2Vec G n) :
    ∑ i : Fin n, groupTrace (entryCLM i i (S + T)) =
      (∑ i : Fin n, groupTrace (entryCLM i i S)) +
      ∑ i : Fin n, groupTrace (entryCLM i i T) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : entryCLM i i (S + T) = entryCLM i i S + entryCLM i i T := by
    ext f g; simp [entryCLM_apply]
  rw [he, map_add]

private lemma sum_groupTrace_smul {G : Type*} [Group G] {n : ℕ} (c : ℂ)
    (T : l2Vec G n →L[ℂ] l2Vec G n) :
    ∑ i : Fin n, groupTrace (entryCLM i i (c • T)) =
      c * ∑ i : Fin n, groupTrace (entryCLM i i T) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : entryCLM i i (c • T) = c • entryCLM i i T := by ext f g; simp [entryCLM_apply]
  rw [he, map_smul, smul_eq_mul]

/-- **Exact eventual equality of polynomial traces in `A^* A`.** For every polynomial `p : ℂ[X]`,
`tr_{L(Γ/Γ_k)}(p(A_k^* A_k)) = tr_{L(Γ)}(p(A^* A))` for all sufficiently large `k`. -/
theorem eventually_matrixTrace_aeval_eq {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) (p : Polynomial ℂ) :
    ∀ᶠ k in atTop,
      letI := hN.normal k
      matrixTrace n (Polynomial.aeval ((matrixToL2 (quotientMatrix (N k) A)).adjoint ∘L
          matrixToL2 (quotientMatrix (N k) A)) p) =
        matrixTrace n (Polynomial.aeval ((matrixToL2 A).adjoint ∘L matrixToL2 A) p) := by
  set B := groupMatrixGram A
  have hC : ∀ p : Polynomial ℂ, ∀ᶠ k in atTop,
      letI := hN.normal k
      (∑ i : Fin n, groupTrace (entryCLM i i
          (Polynomial.aeval (matrixToL2 (quotientMatrix (N k) B)) p))) =
        ∑ i : Fin n, groupTrace (entryCLM i i (Polynomial.aeval (matrixToL2 B) p)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      filter_upwards [h₁, h₂] with k hk1 hk2
      let := hN.normal k
      rw [map_add, map_add, sum_groupTrace_add, sum_groupTrace_add, hk1, hk2]
    | monomial r c =>
      have hall : ∀ᶠ k in atTop, ∀ i : Fin n,
          letI := hN.normal k
          (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (N k)) ((B ^ r) i i)).coeff 1 =
            ((B ^ r) i i).coeff 1 := by
        rw [Filter.eventually_all]
        intro i
        exact eventually_coeff_one_quotient_eq hN ((B ^ r) i i)
      filter_upwards [hall] with k hk
      let := hN.normal k
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
      rw [sum_groupTrace_smul, sum_groupTrace_smul, ← matrixToL2_pow, ← quotientMatrix_pow,
        ← matrixToL2_pow]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [entryCLM_matrixToL2, entryCLM_matrixToL2, groupTrace_intGroupRingToL2,
        groupTrace_intGroupRingToL2]
      exact congrArg (fun z : ℤ => (z : ℂ)) (hk i)
  filter_upwards [hC p] with k hk
  let := hN.normal k
  rw [← matrixToL2_gram, ← matrixToL2_gram, ← quotientMatrix_gram]
  exact congrArg Complex.re hk

/-- **Polynomial trace convergence** for `A ∈ M_{m × n}(ℤ[Γ])`. -/
theorem tendsto_matrixTrace_aeval {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) (p : Polynomial ℂ) :
    Tendsto (fun k =>
        letI := hN.normal k
        matrixTrace n (Polynomial.aeval ((matrixToL2 (quotientMatrix (N k) A)).adjoint ∘L
          matrixToL2 (quotientMatrix (N k) A)) p))
      atTop
      (nhds (matrixTrace n (Polynomial.aeval ((matrixToL2 A).adjoint ∘L matrixToL2 A) p))) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventually_matrixTrace_aeval_eq hN A p)
  exact tendsto_atTop_of_eventually_const (i₀ := K) hK

/-! ### Elementary strong convergence of `(1 - A^* A / K)^r` -/

omit [Group Γ] in
private lemma gram_Q_norm_le {m n : ℕ} (T : l2Vec Γ n →L[ℂ] l2Vec Γ m)
    {K : ℝ} (hK : 1 ≤ K) (hT : ‖T‖ ^ 2 ≤ K) (x : l2Vec Γ n) :
    let P : l2Vec Γ n →L[ℂ] l2Vec Γ n := T.adjoint ∘L T
    let Q : l2Vec Γ n →L[ℂ] l2Vec Γ n := 1 - ((K⁻¹ : ℝ) : ℂ) • P
    ‖Q x‖ ^ 2 = ‖x‖ ^ 2 - 2 * K⁻¹ * ‖T x‖ ^ 2 + (K⁻¹) ^ 2 * ‖P x‖ ^ 2 ∧
    (K⁻¹) ^ 2 * ‖P x‖ ^ 2 ≤ K⁻¹ * ‖T x‖ ^ 2 ∧
    ‖Q x‖ ≤ ‖x‖ := by
  intro P Q
  have hKpos : 0 < K := by linarith
  have hPnorm_sq : ‖P x‖ ^ 2 ≤ K * ‖T x‖ ^ 2 := by
    calc ‖P x‖ ^ 2 = ‖T.adjoint (T x)‖ ^ 2 := rfl
      _ ≤ (‖T.adjoint‖ * ‖T x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
      _ = ‖T‖ ^ 2 * ‖T x‖ ^ 2 := by rw [mul_pow, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ K * ‖T x‖ ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have hsq : ‖Q x‖ ^ 2 = ‖x‖ ^ 2 - 2 * K⁻¹ * ‖T x‖ ^ 2 + (K⁻¹) ^ 2 * ‖P x‖ ^ 2 := by
    change ‖x - ((K⁻¹ : ℝ) : ℂ) • P x‖ ^ 2 = _
    rw [norm_sub_sq (𝕜 := ℂ)]
    have hin : RCLike.re ⟪x, ((K⁻¹ : ℝ) : ℂ) • P x⟫_ℂ = K⁻¹ * ‖T x‖ ^ 2 := by
      change (⟪x, ((K⁻¹ : ℝ) : ℂ) • P x⟫_ℂ).re = _
      rw [inner_smul_right, Complex.re_ofReal_mul]
      change K⁻¹ * (⟪x, T.adjoint (T x)⟫_ℂ).re = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hre : (⟪T x, T x⟫_ℂ).re = ‖T x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T x)
      rw [hre]
    have hns : ‖((K⁻¹ : ℝ) : ℂ) • P x‖ ^ 2 = (K⁻¹) ^ 2 * ‖P x‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
    rw [hin, hns]; ring
  have hbd : (K⁻¹) ^ 2 * ‖P x‖ ^ 2 ≤ K⁻¹ * ‖T x‖ ^ 2 := by
    calc (K⁻¹) ^ 2 * ‖P x‖ ^ 2 ≤ (K⁻¹) ^ 2 * (K * ‖T x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hPnorm_sq (sq_nonneg _)
      _ = K⁻¹ * ‖T x‖ ^ 2 := by field_simp
  have hle : ‖Q x‖ ≤ ‖x‖ := by
    have hsq_le : ‖Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖T x‖, inv_nonneg.mpr hKpos.le]
    nlinarith [norm_nonneg (Q x), norm_nonneg x]
  exact ⟨hsq, hbd, hle⟩

omit [Group Γ] in
private lemma gram_Q_inner {m n : ℕ} (T : l2Vec Γ n →L[ℂ] l2Vec Γ m)
    {K : ℝ} (hK : 1 ≤ K) (hT : ‖T‖ ^ 2 ≤ K) (x : l2Vec Γ n) :
    let Q : l2Vec Γ n →L[ℂ] l2Vec Γ n := 1 - ((K⁻¹ : ℝ) : ℂ) • (T.adjoint ∘L T)
    (⟪x, Q x⟫_ℂ).re = ‖x‖ ^ 2 - K⁻¹ * ‖T x‖ ^ 2 ∧ 0 ≤ (⟪x, Q x⟫_ℂ).re := by
  intro Q
  have hKpos : 0 < K := by linarith
  have heq : (⟪x, Q x⟫_ℂ).re = ‖x‖ ^ 2 - K⁻¹ * ‖T x‖ ^ 2 := by
    have h1 : ⟪x, Q x⟫_ℂ = ⟪x, x⟫_ℂ - ((K⁻¹ : ℝ) : ℂ) * ⟪T x, T x⟫_ℂ := by
      change ⟪x, x - ((K⁻¹ : ℝ) : ℂ) • T.adjoint (T x)⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, Complex.sub_re, Complex.re_ofReal_mul]
    have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have htx : (⟪T x, T x⟫_ℂ).re = ‖T x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T x)
    rw [hx, htx]
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : ‖T x‖ ^ 2 ≤ K * ‖x‖ ^ 2 := by
    calc ‖T x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
      _ = ‖T‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
      _ ≤ K * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have h2 : K⁻¹ * ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc K⁻¹ * ‖T x‖ ^ 2 ≤ K⁻¹ * (K * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hKpos.le)
      _ = ‖x‖ ^ 2 := by field_simp
  linarith

/-- Monotonicity and strong-limit convergence of `tr_{L(Γ)}((1 - A^* A / K)^r)` to
`dim_{L(Γ)}(ker A)`. -/
theorem gram_trace_tendsto_l2Dim_ker {m n : ℕ}
    (T : l2Vec Γ n →L[ℂ] l2Vec Γ m) {K : ℝ} (hK : 1 ≤ K) (hT : ‖T‖ ^ 2 ≤ K) :
    let Q := 1 - ((K⁻¹ : ℝ) : ℂ) • (T.adjoint ∘L T)
    Antitone (fun r => matrixTrace n (Q ^ r)) ∧
    Tendsto (fun r => matrixTrace n (Q ^ r)) atTop (nhds (l2Dim T.ker)) ∧
    (∀ r, l2Dim T.ker ≤ matrixTrace n (Q ^ r)) := by
  intro Q
  set P : l2Vec Γ n →L[ℂ] l2Vec Γ n := T.adjoint ∘L T
  have hKpos : 0 < K := by linarith
  have hPself : P.adjoint = P := by
    simp [P, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hQself : Q.adjoint = Q := by
    change (1 - ((K⁻¹ : ℝ) : ℂ) • P).adjoint = 1 - ((K⁻¹ : ℝ) : ℂ) • P
    rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, star_smul,
      ContinuousLinearMap.star_eq_adjoint, hPself]
    simp
  have hQpow_adj : ∀ r, (Q ^ r).adjoint = Q ^ r := by
    intro r
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      hQself]
  have hQpow_norm : ∀ r x, ‖(Q ^ r) x‖ ≤ ‖x‖ := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp]
      exact (gram_Q_norm_le T hK hT _).2.2.trans (ih x)
  have hsplit : ∀ x r,
      ⟪x, (Q ^ (2 * r)) x⟫_ℂ = ⟪(Q ^ r) x, (Q ^ r) x⟫_ℂ ∧
      ⟪x, (Q ^ (2 * r + 1)) x⟫_ℂ = ⟪(Q ^ r) x, Q ((Q ^ r) x)⟫_ℂ := by
    intro x r
    constructor
    · rw [two_mul, pow_add, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        hQpow_adj r]
    · rw [show 2 * r + 1 = r + (1 + r) by omega, pow_add, pow_add, pow_one, mul_apply_eq_comp,
        mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hQpow_adj r]
  have hnonneg : ∀ x r, 0 ≤ (⟪x, (Q ^ r) x⟫_ℂ).re := by
    intro x r
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, ← two_mul, (hsplit x t).1]
      have hre : (⟪(Q ^ t) x, (Q ^ t) x⟫_ℂ).re = ‖(Q ^ t) x‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hre]; positivity
    · rw [ht, (hsplit x t).2]
      exact (gram_Q_inner T hK hT _).2
  have hanti_x : ∀ x, Antitone (fun r => (⟪x, (Q ^ r) x⟫_ℂ).re) := fun x =>
    antitone_nat_of_succ_le fun r => by
      rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, ← two_mul, (hsplit x t).1, (hsplit x t).2, (gram_Q_inner T hK hT _).1]
        have hre : (⟪(Q ^ t) x, (Q ^ t) x⟫_ℂ).re = ‖(Q ^ t) x‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [hre]
        have : 0 ≤ K⁻¹ * ‖T ((Q ^ t) x)‖ ^ 2 := by positivity
        linarith
      · rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, (hsplit x (t + 1)).1,
          (hsplit x t).2, (gram_Q_inner T hK hT _).1]
        have hre : (⟪(Q ^ (t + 1)) x, (Q ^ (t + 1)) x⟫_ℂ).re = ‖(Q ^ (t + 1)) x‖ ^ 2 :=
          inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [hre, show (Q ^ (t + 1)) x = Q ((Q ^ t) x) by rw [pow_succ', mul_apply_eq_comp]]
        obtain ⟨hsq, hbd, _⟩ := gram_Q_norm_le T hK hT ((Q ^ t) x)
        linarith
  have hQcommP : ∀ r, (Q ^ r) ∘L P = P ∘L (Q ^ r) := by
    have h1 : Commute Q P := by
      change Q * P = P * Q
      apply ContinuousLinearMap.ext; intro x
      change (1 - ((K⁻¹ : ℝ) : ℂ) • P) (P x) = P ((1 - ((K⁻¹ : ℝ) : ℂ) • P) x)
      simp [map_sub, map_smul]
    intro r
    exact h1.pow_left r
  have hconv_range : ∀ y, Tendsto (fun r => (Q ^ r) (P y)) atTop (nhds 0) := by
    intro y
    have hbdd : BddBelow (Set.range fun r => (⟪y, (Q ^ r) y⟫_ℂ).re) :=
      ⟨0, by rintro _ ⟨r, rfl⟩; exact hnonneg y r⟩
    have hlim := tendsto_atTop_ciInf (hanti_x y) hbdd
    have hdiff : Tendsto (fun r =>
        (⟪y, (Q ^ (2 * r)) y⟫_ℂ).re - (⟪y, (Q ^ (2 * r + 1)) y⟫_ℂ).re) atTop (nhds 0) := by
      have h1 := hlim.comp (StrictMono.tendsto_atTop fun a b hab => by omega : Tendsto (2 * ·) _ _)
      have h2 := hlim.comp (StrictMono.tendsto_atTop fun a b hab => by omega : Tendsto (fun r => 2 * r + 1) _ _)
      simpa using h1.sub h2
    have hTnorm_sq : Tendsto (fun r => ‖T ((Q ^ r) y)‖ ^ 2) atTop (nhds 0) := by
      have hmul := hdiff.const_mul K
      rw [mul_zero] at hmul
      refine hmul.congr fun r => ?_
      rw [(hsplit y r).1, (hsplit y r).2, (gram_Q_inner T hK hT _).1]
      have hre : (⟪(Q ^ r) y, (Q ^ r) y⟫_ℂ).re = ‖(Q ^ r) y‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hre]; field_simp; ring
    have hTnorm : Tendsto (fun r => ‖T ((Q ^ r) y)‖) atTop (nhds 0) := by
      have hsq : Tendsto (fun r => Real.sqrt (‖T ((Q ^ r) y)‖ ^ 2)) atTop (nhds 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.tendsto 0).comp hTnorm_sq
      exact hsq.congr fun r => Real.sqrt_sq (norm_nonneg _)
    refine squeeze_zero_norm (fun r => ?_)
      (by have h := hTnorm.const_mul ‖T‖; rw [mul_zero] at h; exact h)
    have hswap : (Q ^ r) (P y) = T.adjoint (T ((Q ^ r) y)) :=
      congrArg (fun R => R y) (hQcommP r)
    rw [hswap]
    exact (ContinuousLinearMap.le_opNorm T.adjoint (T ((Q ^ r) y))).trans_eq
      (by rw [ContinuousLinearMap.adjoint.norm_map])
  let : CompleteSpace T.ker := T.isClosed_ker.isComplete.completeSpace_coe
  let : T.ker.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hconv : ∀ x, Tendsto (fun r => (Q ^ r) x) atTop (nhds (T.ker.starProjection x)) := by
    intro x
    set u := T.kerᗮ.starProjection x
    set v := T.ker.starProjection x
    have hxsplit : x = u + v := by simp [u, v, add_comm]
    have hvfix : ∀ r, (Q ^ r) v = v := by
      have hv1 : Q v = v := by
        have hv0 : T v = 0 := T.ker.starProjection_apply_mem x
        change v - ((K⁻¹ : ℝ) : ℂ) • T.adjoint (T v) = v
        rw [hv0, map_zero, smul_zero, sub_zero]
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, hv1]
    have hclP : P.range.topologicalClosure = T.kerᗮ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, P.orthogonal_range, hPself,
        ContinuousLinearMap.ker_adjoint_comp_self T]
    have hu_cl : u ∈ closure (P.range : Set (l2Vec Γ n)) := by
      change u ∈ P.range.topologicalClosure
      rw [hclP]
      exact T.kerᗮ.starProjection_apply_mem x
    have hconv_u : Tendsto (fun r => (Q ^ r) u) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hu_cl (δ / 3) (by positivity)
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (hconv_range y) (δ / 3) (by positivity)
      refine ⟨R, fun r hr => ?_⟩
      rw [dist_zero_right]
      have htri : ‖(Q ^ r) u‖ ≤ ‖(Q ^ r) (u - P y)‖ + ‖(Q ^ r) (P y)‖ := by
        calc ‖(Q ^ r) u‖ = ‖(Q ^ r) (u - P y) + (Q ^ r) (P y)‖ := by rw [← map_add, sub_add_cancel]
          _ ≤ ‖(Q ^ r) (u - P y)‖ + ‖(Q ^ r) (P y)‖ := norm_add_le _ _
      have h1 : ‖(Q ^ r) (u - P y)‖ < δ / 3 :=
        (hQpow_norm r _).trans_lt (by rwa [← dist_eq_norm])
      have h2 : ‖(Q ^ r) (P y)‖ < δ / 3 := by
        simpa [dist_zero_right] using hR r hr
      linarith
    have h := hconv_u.add_const v
    rw [zero_add] at h
    exact h.congr fun r => by rw [hxsplit, map_add, hvfix r]
  have hanti : Antitone (fun r => matrixTrace n (Q ^ r)) := by
    intro a b hab
    dsimp only
    rw [matrixTrace_eq_sum_inner, matrixTrace_eq_sum_inner]
    exact Finset.sum_le_sum fun i _ => hanti_x (stdBasis n i) hab
  have htr : Tendsto (fun r => matrixTrace n (Q ^ r)) atTop
      (nhds (matrixTrace n T.ker.starProjection)) := by
    simp only [matrixTrace_eq_sum_inner]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_re.tendsto _).comp
      ((continuous_const.inner continuous_id).tendsto _ |>.comp (hconv (stdBasis n i)))
  rw [← l2Dim_eq_matrixTrace_starProjection T.ker T.isClosed_ker] at htr
  have hle : ∀ r, l2Dim T.ker ≤ matrixTrace n (Q ^ r) := fun r =>
    le_of_tendsto htr (Filter.eventually_atTop.mpr ⟨r, fun s hs => hanti hs⟩)
  exact ⟨hanti, htr, hle⟩

/-! ### Finite-group integer Gram matrix bridge -/

/-- The integer matrix representing `matrixToL2 A` in the standard orthonormal basis of
`ℓ²(G)^n → ℓ²(G)^m` when `G` is finite. -/
def intMatrixOfGroupMatrix {G : Type*} [Group G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G)) :
    Matrix (Fin m × G) (Fin n × G) ℤ :=
  Matrix.of fun p q => (A p.1 q.1).coeff (p.2 * q.2⁻¹)

/-- The PSD integer Gram matrix `A_ℤᵀ A_ℤ` representing `(matrixToL2 A)^* ∘ (matrixToL2 A)` on
`ℓ²(G)^n`. -/
def intGramMatrix {G : Type*} [Group G] [Fintype G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G)) :
    Matrix (Fin n × G) (Fin n × G) ℤ :=
  (intMatrixOfGroupMatrix A).transpose * intMatrixOfGroupMatrix A

private lemma intGramMatrix_map_eq_conjTranspose_mul {G : Type*} [Group G] [Fintype G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G)) :
    (intGramMatrix A).map (Int.castRingHom ℂ) =
      ((intMatrixOfGroupMatrix A).map (Int.castRingHom ℂ))ᴴ *
      ((intMatrixOfGroupMatrix A).map (Int.castRingHom ℂ)) := by
  ext p q
  simp [intGramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]

open Classical in
theorem intGramMatrix_posSemidef {G : Type*} [Group G] [Fintype G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G)) :
    ((intGramMatrix A).map (Int.castRingHom ℂ)).PosSemidef := by
  rw [intGramMatrix_map_eq_conjTranspose_mul]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private def stdONB {G : Type*} [Group G] [Fintype G] (n : ℕ) :
    OrthonormalBasis (Fin n × G) ℂ (l2Vec G n) := by
  classical
  let e : Fin n × G → l2Vec G n := fun p => coordIncl n p.1 (pointMass p.2)
  have hON : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, g⟩ ⟨j, h⟩
    simp only [e, PiLp.inner_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [coordIncl_apply, pointMass, lp.inner_single_left, Pi.single_apply]
      · intro k _ hk; simp [hk]
      · simp
    · have hz : ∀ k : Fin n, ⟪coordIncl n i (pointMass g) k, coordIncl n j (pointMass h) k⟫_ℂ = 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
      rw [Finset.sum_eq_zero fun k _ => hz k, ite_eq_right (fun hp => hij (congrArg Prod.fst hp))]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    intro x _
    have hx : x = ∑ p : Fin n × G, (x p.1 p.2) • e p := by
      ext i g
      rw [Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [e, WithLp.ofLp_sum, Finset.sum_apply, lp.coeFn_sum]
        rw [Finset.sum_eq_single g]
        · simp [pointMass_apply]
        · intro h _ hh; simp [pointMass_apply, hh.symm]
        · simp
      · intro j _ hj; simp [e, hj.symm]
      · simp
    rw [hx]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  exact OrthonormalBasis.mk hON hspan

private lemma intMatrix_toMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G)) :
    LinearMap.toMatrix (stdONB n).toBasis (stdONB m).toBasis (matrixToL2 A).toLinearMap =
      (intMatrixOfGroupMatrix A).map (Int.castRingHom ℂ) := by
  ext ⟨i, g⟩ ⟨j, h⟩
  have htoM : LinearMap.toMatrix (stdONB n).toBasis (stdONB m).toBasis (matrixToL2 A).toLinearMap
      (i, g) (j, h) = ⟪stdONB m (i, g), matrixToL2 A (stdONB n (j, h))⟫_ℂ := by
    have := (stdONB m).repr_apply_apply (matrixToL2 A (stdONB n (j, h))) (i, g)
    simpa [LinearMap.toMatrix_apply] using this
  rw [htoM]
  have hbm : stdONB m (i, g) = coordIncl m i (pointMass g) := by
    simp [stdONB, OrthonormalBasis.coe_mk]
  have hbn : stdONB n (j, h) = coordIncl n j (pointMass h) := by
    simp [stdONB, OrthonormalBasis.coe_mk]
  rw [hbm, hbn, ← adjoint_coordProj, ContinuousLinearMap.adjoint_inner_left]
  change ⟪pointMass g, entryCLM i j (matrixToL2 A) (pointMass h)⟫_ℂ = _
  rw [entryCLM_matrixToL2]
  have hpm : ⟪pointMass g, intGroupRingToL2 (A i j) (pointMass h)⟫_ℂ =
      intGroupRingToL2 (A i j) (pointMass h) g := by
    rw [lp.inner_eq_tsum, tsum_eq_single g]
    · simp [pointMass_apply]
    · intro k hk; simp [pointMass_apply, hk]
  rw [hpm, intGroupRingToL2_apply_pointMass]
  simp [intMatrixOfGroupMatrix]

private lemma intGramMatrix_toMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G)) :
    LinearMap.toMatrix (stdONB n).toBasis (stdONB n).toBasis
      ((matrixToL2 A).adjoint ∘L matrixToL2 A).toLinearMap =
      (intGramMatrix A).map (Int.castRingHom ℂ) := by
  classical
  have hadj : LinearMap.toMatrix (stdONB m).toBasis (stdONB n).toBasis
      (matrixToL2 A).adjoint.toLinearMap =
      ((intMatrixOfGroupMatrix A).map (Int.castRingHom ℂ))ᴴ := by
    ext p q
    have h1 : LinearMap.toMatrix (stdONB m).toBasis (stdONB n).toBasis
        (matrixToL2 A).adjoint.toLinearMap p q =
        ⟪stdONB n p, (matrixToL2 A).adjoint (stdONB m q)⟫_ℂ := by
      simpa [LinearMap.toMatrix_apply] using
        (stdONB n).repr_apply_apply ((matrixToL2 A).adjoint (stdONB m q)) p
    have h2 : LinearMap.toMatrix (stdONB n).toBasis (stdONB m).toBasis
        (matrixToL2 A).toLinearMap q p =
        ⟪stdONB m q, matrixToL2 A (stdONB n p)⟫_ℂ := by
      simpa [LinearMap.toMatrix_apply] using
        (stdONB m).repr_apply_apply (matrixToL2 A (stdONB n p)) q
    rw [h1, Matrix.conjTranspose_apply, ← intMatrix_toMatrix A, h2,
      ContinuousLinearMap.adjoint_inner_right, RCLike.star_def, inner_conj_symm]
  rw [intGramMatrix_map_eq_conjTranspose_mul, ← hadj, ← intMatrix_toMatrix A,
    ← LinearMap.toMatrix_comp]
  rfl

private lemma finite_group_gram_bridge {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ G))
    {K : ℝ} (hnorm : ‖matrixToL2 A‖ ^ 2 ≤ K) :
    let hPSD := intGramMatrix_posSemidef A
    let Q := 1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 A).adjoint ∘L matrixToL2 A)
    (∀ i, hPSD.isHermitian.eigenvalues i ≤ K) ∧
    Module.finrank ℂ (LinearMap.ker ((intGramMatrix A).map (Int.castRingHom ℂ)).mulVecLin) =
      Module.finrank ℂ (matrixToL2 A).ker ∧
    (∀ r : ℕ, (Fintype.card G : ℝ) * matrixTrace n (Q ^ r) =
      ∑ i : Fin n × G, (1 - hPSD.isHermitian.eigenvalues i / K) ^ r) := by
  classical
  intro hPSD Q
  set Bc := (intGramMatrix A).map (Int.castRingHom ℂ)
  set P := (matrixToL2 A).adjoint ∘L matrixToL2 A
  let e : l2Vec G n ≃ₗ[ℂ] (Fin n × G → ℂ) :=
    (stdONB n).repr.toLinearEquiv.trans (EuclideanSpace.equiv (Fin n × G) ℂ).toLinearEquiv
  have hrep_eq : ∀ z : l2Vec G n, ⇑((stdONB n).toBasis.repr z) = e z := by
    intro z; funext q; exact (stdONB n).coe_toBasis_repr_apply z q
  have hconj : ∀ x : l2Vec G n, e (P x) = Bc.mulVec (e x) := by
    intro x
    change e (P x) = ((intGramMatrix A).map (Int.castRingHom ℂ)).mulVec (e x)
    rw [← hrep_eq (P x), ← hrep_eq x, ← intGramMatrix_toMatrix A]
    exact (LinearMap.toMatrix_mulVec_repr (stdONB n).toBasis (stdONB n).toBasis P.toLinearMap x).symm
  have hconj_aeval : ∀ (p : Polynomial ℂ) (x : l2Vec G n),
      e (Polynomial.aeval P p x) = (Polynomial.aeval Bc p).mulVec (e x) := by
    let φ : (l2Vec G n →L[ℂ] l2Vec G n) →ₐ[ℂ] Matrix (Fin n × G) (Fin n × G) ℂ :=
      { toFun := fun R => LinearMap.toMatrix (stdONB n).toBasis (stdONB n).toBasis R.toLinearMap
        map_one' := by exact LinearMap.toMatrix_id (stdONB n).toBasis
        map_mul' := fun R S => LinearMap.toMatrix_comp _ _ _ R.toLinearMap S.toLinearMap
        map_zero' := map_zero _
        map_add' := fun R S => map_add _ R.toLinearMap S.toLinearMap
        commutes' := fun c => by
          ext p q
          simp [LinearMap.toMatrix_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply] }
    intro p x
    have hφP : φ P = Bc := intGramMatrix_toMatrix A
    have hmat : φ (Polynomial.aeval P p) = Polynomial.aeval Bc p := by
      rw [← hφP]
      exact (Polynomial.aeval_algHom_apply φ P p).symm
    rw [← hrep_eq (Polynomial.aeval P p x), ← hrep_eq x, ← hmat]
    exact (LinearMap.toMatrix_mulVec_repr (stdONB n).toBasis (stdONB n).toBasis
      (Polynomial.aeval P p).toLinearMap x).symm
  have heig_le : ∀ i : Fin n × G, hPSD.isHermitian.eigenvalues i ≤ K := by
    intro i
    let v : EuclideanSpace ℂ (Fin n × G) := hPSD.isHermitian.eigenvectorBasis i
    let x : l2Vec G n := (stdONB n).repr.symm v
    have hxn : ‖x‖ = 1 := by
      change ‖(stdONB n).repr.symm (hPSD.isHermitian.eigenvectorBasis i)‖ = 1
      rw [(stdONB n).repr.symm.norm_map, hPSD.isHermitian.eigenvectorBasis.orthonormal.1 i]
    have hinner : (⟪x, P x⟫_ℂ).re = hPSD.isHermitian.eigenvalues i := by
      have h1 : ⟪x, P x⟫_ℂ = ⟪v, WithLp.toLp 2 (Bc.mulVec v.ofLp)⟫_ℂ := by
        have hx1 := (stdONB n).repr.inner_map_map x (P x)
        rw [← hx1]
        have hrx : (stdONB n).repr x = v := (stdONB n).repr.apply_symm_apply v
        have hrepr : (stdONB n).repr (P x) = WithLp.toLp 2 (Bc.mulVec v.ofLp) := by
          apply WithLp.ofLp_injective
          exact (hconj x).trans (by rw [show e x = v.ofLp from congrArg WithLp.ofLp hrx])
        rw [hrx, hrepr]
      have hmv : WithLp.toLp 2 (Bc.mulVec v.ofLp) = (hPSD.isHermitian.eigenvalues i : ℂ) • v := by
        apply WithLp.ofLp_injective
        exact hPSD.isHermitian.mulVec_eigenvectorBasis i
      rw [h1, hmv, inner_smul_right]
      have hvv : ⟪v, v⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hPSD.isHermitian.eigenvectorBasis.orthonormal.1 i]
        simp
      rw [hvv, mul_one]
      simp
    have hTx : ‖matrixToL2 A x‖ ^ 2 ≤ K := by
      calc ‖matrixToL2 A x‖ ^ 2
          ≤ (‖matrixToL2 A‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        _ = ‖matrixToL2 A‖ ^ 2 := by rw [hxn, mul_one]
        _ ≤ K := hnorm
    have hPx : (⟪x, P x⟫_ℂ).re = ‖matrixToL2 A x‖ ^ 2 := by
      change (⟪x, (matrixToL2 A).adjoint (matrixToL2 A x)⟫_ℂ).re = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    linarith
  have hker_eq : Module.finrank ℂ (LinearMap.ker Bc.mulVecLin) =
      Module.finrank ℂ (matrixToL2 A).ker := by
    have hPker : P.ker = (matrixToL2 A).ker :=
      ContinuousLinearMap.ker_adjoint_comp_self (matrixToL2 A)
    rw [← hPker]
    have hsub : (LinearMap.ker P.toLinearMap).map e.toLinearMap = LinearMap.ker Bc.mulVecLin := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        change Bc.mulVec (e x) = 0
        rw [← hconj x, show P x = 0 from hx, map_zero]
      · intro hv
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        change P (e.symm v) = 0
        apply e.injective
        rw [hconj, e.apply_symm_apply, map_zero]
        exact hv
    rw [← hsub]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective
      (LinearMap.ker P.toLinearMap)).finrank_eq.symm
  have hQpow_eq : ∀ s : ℕ, IsGammaEquiv (Q ^ s) := by
    have hQ1 : IsGammaEquiv Q := by
      have hPeq : IsGammaEquiv P :=
        (matrixToL2_isGammaEquiv A).adjoint.comp (matrixToL2_isGammaEquiv A)
      intro g
      simp [Q, P, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.smul_comp, hPeq g, isGammaEquiv_one g]
    intro s
    induction s with
    | zero => exact isGammaEquiv_one
    | succ s ih =>
      intro g
      rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih g,
        ContinuousLinearMap.comp_assoc, hQ1 g, ← ContinuousLinearMap.comp_assoc]
  have htr_eq : ∀ r : ℕ, (Fintype.card G : ℝ) * matrixTrace n (Q ^ r) =
      ∑ i : Fin n × G, (1 - hPSD.isHermitian.eigenvalues i / K) ^ r := by
    intro r
    let p : Polynomial ℂ := (1 - Polynomial.C ((K⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ r
    have hQp : Polynomial.aeval P p = Q ^ r := by
      simp [p, Q, P, Algebra.algebraMap_eq_smul_one, one_mul]
    have hQeq : IsGammaEquiv (Q ^ r) := hQpow_eq r
    have hcard_tr : (Fintype.card G : ℝ) * matrixTrace n (Q ^ r) =
        ((Polynomial.aeval Bc p).trace).re := by
      have hdiag : ∀ q : Fin n × G,
          (Polynomial.aeval Bc p) q q = ⟪stdONB n q, (Q ^ r) (stdONB n q)⟫_ℂ := by
        intro q
        have h1 := hconj_aeval p (stdONB n q)
        rw [hQp] at h1
        have h2 := congrArg (fun v : Fin n × G → ℂ => v q) h1
        have heq_unit : e (stdONB n q) = Pi.single q 1 := by
          change ((stdONB n).repr (stdONB n q)).ofLp = Pi.single q 1
          ext q'
          simp [OrthonormalBasis.repr_self, Pi.single_apply, eq_comm]
        rw [heq_unit] at h2
        have hmv : (Polynomial.aeval Bc p).mulVec (Pi.single q 1) q =
            (Polynomial.aeval Bc p) q q := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hrep : e ((Q ^ r) (stdONB n q)) q = ⟪stdONB n q, (Q ^ r) (stdONB n q)⟫_ℂ :=
          (stdONB n).repr_apply_apply _ q
        rw [hmv, hrep] at h2
        exact h2.symm
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Complex.re_sum]
      simp_rw [hdiag]
      have hbm : ∀ (i : Fin n) (g : G), stdONB n (i, g) = coordIncl n i (pointMass g) :=
        fun i g => by simp [stdONB, OrthonormalBasis.coe_mk]
      rw [Fintype.sum_prod_type]
      simp_rw [hbm]
      have hinv : ∀ (i : Fin n) (g : G),
          ⟪coordIncl n i (pointMass g), (Q ^ r) (coordIncl n i (pointMass g))⟫_ℂ =
          ⟪stdBasis n i, (Q ^ r) (stdBasis n i)⟫_ℂ := by
        intro i g
        have hvec : diagRight n g⁻¹ (stdBasis n i) = coordIncl n i (pointMass g) := by
          ext j k
          by_cases hj : j = i
          · subst hj; simp [stdBasis, pointMass_apply]
          · simp [stdBasis, hj]
        rw [← hvec]
        have h := congrArg (fun R => R (stdBasis n i)) (hQeq g⁻¹)
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [← h, diagRight_inner]
      simp_rw [hinv]
      rw [matrixTrace_eq_sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard_tr, trace_aeval_eq_sum_eigenvalues hPSD.isHermitian p, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heval : p.eval (hPSD.isHermitian.eigenvalues i : ℂ) =
        (((1 - hPSD.isHermitian.eigenvalues i / K) ^ r : ℝ) : ℂ) := by
      simp [p, div_eq_inv_mul]
    rw [heval, Complex.ofReal_re]
  exact ⟨heig_le, hker_eq, htr_eq⟩

/-! ### Lück's Approximation Theorem for matrices over `ℤ[Γ]` -/

open Classical in
/-- **Uniform spectral density bound for `A_k^* A_k`.** For `A ∈ M_{m × n}(ℤ[Γ])`, normal
subgroup `N ◁ Γ` of finite index, and any `ε ∈ (0, 1)`, the number of eigenvalues of
`intGramMatrix (quotientMatrix N A)` in `(0, ε]`, divided by `[Γ : N]`, is uniformly bounded by
`n · log (uniformSpectralBound A) / (-log ε)`. -/
theorem luck_spectral_density_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ))
    (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    letI : Fintype (Γ ⧸ N) := Fintype.ofFinite (Γ ⧸ N)
    let hPSD := intGramMatrix_posSemidef (quotientMatrix N A)
    ((Finset.univ.filter fun i : Fin n × (Γ ⧸ N) =>
        0 < hPSD.isHermitian.eigenvalues i ∧ hPSD.isHermitian.eigenvalues i ≤ ε).card : ℝ) /
        (N.index : ℝ) ≤
      (n : ℝ) * (Real.log (uniformSpectralBound A) / (-Real.log ε)) := by
  let _ : Fintype (Γ ⧸ N) := Fintype.ofFinite (Γ ⧸ N)
  intro hPSD
  have hK := one_le_uniformSpectralBound A
  have hnorm := norm_quotient_sq_le_bound N A
  obtain ⟨heig_le, _, _⟩ := finite_group_gram_bridge (quotientMatrix N A) hnorm
  have hbound := card_small_pos_eigenvalues_le (intGramMatrix (quotientMatrix N A)) hPSD
    hK heig_le hε0 hε1
  have hcard : (Fintype.card (Fin n × (Γ ⧸ N)) : ℝ) = (n : ℝ) * (N.index : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_eq_nat_card, Nat.cast_mul]
    rfl
  have hpos : (0 : ℝ) < N.index := by
    rw [Subgroup.index]
    exact Nat.cast_pos.mpr (by rw [← Fintype.card_eq_nat_card]; exact Fintype.card_pos)
  rw [hcard] at hbound
  rw [div_le_iff₀ hpos]
  calc _ ≤ (n : ℝ) * (N.index : ℝ) * (Real.log (uniformSpectralBound A) / (-Real.log ε)) := hbound
    _ = (n : ℝ) * (Real.log (uniformSpectralBound A) / (-Real.log ε)) * (N.index : ℝ) := by ring

/-- **Kazhdan's upper bound (`limsup ≤`).** For any `δ > 0`, eventually
`dim_ℂ ker(A_k) / [Γ : Γ_k] < dim_{L(Γ)}(ker A) + δ`. -/
theorem luck_approximation_limsup {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      letI := hN.normal k
      (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) A)).ker : ℝ) / ((N k).index : ℝ) <
        l2Dim (matrixToL2 A).ker + δ := by
  set K := uniformSpectralBound A
  have hK : 1 ≤ K := one_le_uniformSpectralBound A
  obtain ⟨_, htr_lim, _⟩ := gram_trace_tendsto_l2Dim_ker (matrixToL2 A) hK
    (norm_matrixToL2_sq_le_bound A)
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htr_lim δ hδ)
  have hrt : matrixTrace n ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 A).adjoint ∘L matrixToL2 A)) ^ r) <
      l2Dim (matrixToL2 A).ker + δ := by
    have := hr r le_rfl
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  let p : Polynomial ℂ := (1 - Polynomial.C ((K⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ r
  have hev := eventually_matrixTrace_aeval_eq hN A p
  filter_upwards [hev] with k hk
  classical
  let := hN.normal k
  let := hN.finite_quotient k
  let : Fintype (Γ ⧸ N k) := Fintype.ofFinite (Γ ⧸ N k)
  obtain ⟨heig_le, hker_eq, htr_eq⟩ := finite_group_gram_bridge (quotientMatrix (N k) A)
    (norm_quotient_sq_le_bound (N k) A)
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hlow := (sum_one_sub_div_pow_bounds (intGramMatrix (quotientMatrix (N k) A))
    (intGramMatrix_posSemidef (quotientMatrix (N k) A)) hK heig_le r hε0 hε1).1
  rw [hker_eq, ← htr_eq r] at hlow
  have hidx_pos : (0 : ℝ) < (N k).index := by
    rw [Subgroup.index]
    exact Nat.cast_pos.mpr (by rw [← Fintype.card_eq_nat_card]; exact Fintype.card_pos)
  have hcard_eq : (Fintype.card (Γ ⧸ N k) : ℝ) = ((N k).index : ℝ) := by
    rw [Fintype.card_eq_nat_card]; rfl
  rw [hcard_eq] at hlow
  have htr_eq_k : matrixTrace n
      ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 (quotientMatrix (N k) A)).adjoint ∘L
        matrixToL2 (quotientMatrix (N k) A))) ^ r) =
      matrixTrace n
        ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 A).adjoint ∘L matrixToL2 A)) ^ r) := by
    simpa [p, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hk
  rw [div_lt_iff₀ hidx_pos]
  nlinarith

/-- **Lück's sharp lower bound (`liminf ≥`).** For any `δ > 0`, eventually
`dim_{L(Γ)}(ker A) - δ < dim_ℂ ker(A_k) / [Γ : Γ_k]`. -/
theorem luck_approximation_liminf {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      letI := hN.normal k
      l2Dim (matrixToL2 A).ker - δ <
        (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) A)).ker : ℝ) / ((N k).index : ℝ) := by
  set K := uniformSpectralBound A
  have hK : 1 ≤ K := one_le_uniformSpectralBound A
  have hKpos : 0 < K := by linarith
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  set c : ℝ := 2 * (n : ℝ) * Real.log K + 1
  have hc_pos : 0 < c := by positivity
  set ε : ℝ := Real.exp (-(c / δ))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by have : 0 < c / δ := div_pos hc_pos hδ; linarith)
  have hdens_lt : (n : ℝ) * (Real.log K / (-Real.log ε)) < δ / 2 := by
    have hlogε : -Real.log ε = c / δ := by rw [Real.log_exp]; ring
    rw [hlogε]
    have : (n : ℝ) * (Real.log K / (c / δ)) = ((n : ℝ) * Real.log K / c) * δ := by
      field_simp
    rw [this]
    have hfrac : (n : ℝ) * Real.log K / c < 1 / 2 := by
      rw [div_lt_div_iff₀ hc_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [c]
      linarith
    nlinarith
  have hbase_nn : 0 ≤ 1 - ε / K := by
    have : ε / K ≤ 1 := (div_le_one hKpos).mpr (by linarith)
    linarith
  have hbase_lt : 1 - ε / K < 1 := by
    have : 0 < ε / K := div_pos hε0 hKpos
    linarith
  have hpow_lim : Tendsto (fun r : ℕ => (n : ℝ) * (1 - ε / K) ^ r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).const_mul (n : ℝ)
  obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp hpow_lim (δ / 2) (by positivity)
  have hpow_lt : (n : ℝ) * (1 - ε / K) ^ r < δ / 2 := by
    have := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  obtain ⟨_, _, htr_ge⟩ := gram_trace_tendsto_l2Dim_ker (matrixToL2 A) hK
    (norm_matrixToL2_sq_le_bound A)
  let p : Polynomial ℂ := (1 - Polynomial.C ((K⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ r
  have hev := eventually_matrixTrace_aeval_eq hN A p
  filter_upwards [hev] with k hk
  classical
  let := hN.normal k
  let := hN.finite_quotient k
  let : Fintype (Γ ⧸ N k) := Fintype.ofFinite (Γ ⧸ N k)
  obtain ⟨heig_le, hker_eq, htr_eq⟩ := finite_group_gram_bridge (quotientMatrix (N k) A)
    (norm_quotient_sq_le_bound (N k) A)
  have hup := (sum_one_sub_div_pow_bounds (intGramMatrix (quotientMatrix (N k) A))
    (intGramMatrix_posSemidef (quotientMatrix (N k) A)) hK heig_le r hε0 hε1).2
  rw [hker_eq, ← htr_eq r] at hup
  have hidx_pos : (0 : ℝ) < (N k).index := by
    rw [Subgroup.index]
    exact Nat.cast_pos.mpr (by rw [← Fintype.card_eq_nat_card]; exact Fintype.card_pos)
  have hcard_eq : (Fintype.card (Γ ⧸ N k) : ℝ) = ((N k).index : ℝ) := by
    rw [Fintype.card_eq_nat_card]; rfl
  have hcard_prod : (Fintype.card (Fin n × (Γ ⧸ N k)) : ℝ) = (n : ℝ) * ((N k).index : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hcard_eq]
  rw [hcard_eq, hcard_prod] at hup
  have htr_eq_k : matrixTrace n
      ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 (quotientMatrix (N k) A)).adjoint ∘L
        matrixToL2 (quotientMatrix (N k) A))) ^ r) =
      matrixTrace n
        ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 A).adjoint ∘L matrixToL2 A)) ^ r) := by
    simpa [p, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hk
  have hdiv : matrixTrace n ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 A).adjoint ∘L
      matrixToL2 A)) ^ r) ≤
      (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) A)).ker : ℝ) / ((N k).index : ℝ) +
        (n : ℝ) * (Real.log K / (-Real.log ε)) + (n : ℝ) * (1 - ε / K) ^ r := by
    rw [← htr_eq_k]
    have := div_le_div_of_nonneg_right hup hidx_pos.le
    rw [mul_div_cancel_left₀ _ hidx_pos.ne'] at this
    calc matrixTrace n ((1 - ((K⁻¹ : ℝ) : ℂ) • ((matrixToL2 (quotientMatrix (N k) A)).adjoint ∘L
          matrixToL2 (quotientMatrix (N k) A))) ^ r)
        ≤ ((Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) A)).ker : ℝ) +
            (n : ℝ) * ((N k).index : ℝ) * (Real.log K / (-Real.log ε) + (1 - ε / K) ^ r)) /
            ((N k).index : ℝ) := this
      _ = (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) A)).ker : ℝ) / ((N k).index : ℝ) +
            (n : ℝ) * (Real.log K / (-Real.log ε)) + (n : ℝ) * (1 - ε / K) ^ r := by
          field_simp; ring
  linarith [htr_ge r]

/-- **Lück's Approximation Theorem for matrices over `ℤ[Γ]`** (Lück 1994 Theorem 2.3 /
*L²-Invariants* Theorem 13.3). For any discrete group `Γ`, residual chain `N`, and matrix
`A ∈ M_{m × n}(ℤ[Γ])`,
`lim_{k → ∞} dim_ℂ ker(A_k) / [Γ : Γ_k] = dim_{L(Γ)}(ker A^{(2)})`. -/
theorem luck_approximation_matrix {N : ℕ → Subgroup Γ} (hN : IsResidualChain N) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (MonoidAlgebra ℤ Γ)) :
    Tendsto (fun k =>
        letI := hN.normal k
        (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) A)).ker : ℝ) / ((N k).index : ℝ))
      atTop (nhds (l2Dim (matrixToL2 A).ker)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hev := (luck_approximation_limsup hN A hδ).and (luck_approximation_liminf hN A hδ)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hu, hl⟩ := hK k hk
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Lück's Approximation Theorem for `L²`-Betti numbers -/

/-- A free finite-type `ℤ[Γ]`-chain complex supported in nonnegative degrees, with differentials
`d p : M_{dim p × dim (p + 1)}(ℤ[Γ])` acting on column vectors by left multiplication (hence right
`ℤ[Γ]`-linear). -/
structure IntGroupRingChainComplex (Γ : Type*) [Group Γ] where
  dim : ℕ → ℕ
  d : ∀ p : ℕ, Matrix (Fin (dim p)) (Fin (dim (p + 1))) (MonoidAlgebra ℤ Γ)
  d_mul_d : ∀ p : ℕ, d p * d (p + 1) = 0

/-- The Hilbert `L(Γ)`-chain complex induced by a free finite-type `ℤ[Γ]`-chain complex. -/
def IntGroupRingChainComplex.toL2ChainComplex (C : IntGroupRingChainComplex Γ) :
    L2ChainComplex Γ where
  dim := C.dim
  d p := matrixToL2 (C.d p)
  d_equiv p := matrixToL2_isGammaEquiv (C.d p)
  d_comp_d p := by rw [← matrixToL2_mul, C.d_mul_d p, matrixToL2_zero]

/-- The induced ring homomorphism `ℤ[Γ] →+* ℂ[Γ / N]`. -/
def intToComplexQuotient (N : Subgroup Γ) [N.Normal] :
    MonoidAlgebra ℤ Γ →+* MonoidAlgebra ℂ (Γ ⧸ N) :=
  (MonoidAlgebra.mapRingHom (Γ ⧸ N) (Int.castRingHom ℂ)).comp
    (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N))

/-- The `p`-th differential of the algebraic complex `C ⊗_{ℤ[Γ]} ℂ[Γ / N]`, identified via
`ℤ[Γ]^d ⊗_{ℤ[Γ]} ℂ[Γ / N] ≅ ℂ[Γ / N]^d`. -/
def IntGroupRingChainComplex.quotientAlgDiff (C : IntGroupRingChainComplex Γ)
    (N : Subgroup Γ) [N.Normal] (p : ℕ) :
    (Fin (C.dim (p + 1)) → MonoidAlgebra ℂ (Γ ⧸ N)) →ₗ[ℂ]
    (Fin (C.dim p) → MonoidAlgebra ℂ (Γ ⧸ N)) where
  toFun x i := ∑ j : Fin (C.dim (p + 1)), intToComplexQuotient N (C.d p i j) * x j
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul_comm]

/-- Cycles of `C ⊗_{ℤ[Γ]} ℂ[Γ / N]` in degree `p`. -/
def IntGroupRingChainComplex.quotientAlgCycles (C : IntGroupRingChainComplex Γ)
    (N : Subgroup Γ) [N.Normal] :
    (p : ℕ) → Submodule ℂ (Fin (C.dim p) → MonoidAlgebra ℂ (Γ ⧸ N))
  | 0 => ⊤
  | p + 1 => LinearMap.ker (C.quotientAlgDiff N p)

/-- Boundaries of `C ⊗_{ℤ[Γ]} ℂ[Γ / N]` in degree `p`. -/
def IntGroupRingChainComplex.quotientAlgBoundaries (C : IntGroupRingChainComplex Γ)
    (N : Subgroup Γ) [N.Normal] (p : ℕ) :
    Submodule ℂ (Fin (C.dim p) → MonoidAlgebra ℂ (Γ ⧸ N)) :=
  LinearMap.range (C.quotientAlgDiff N p)

theorem IntGroupRingChainComplex.quotientAlgBoundaries_le_cycles
    (C : IntGroupRingChainComplex Γ) (N : Subgroup Γ) [N.Normal] (p : ℕ) :
    C.quotientAlgBoundaries N p ≤ C.quotientAlgCycles N p := by
  cases p with
  | zero => exact le_top
  | succ p =>
    rintro _ ⟨x, rfl⟩
    change (fun i => ∑ j : Fin (C.dim (p + 1)), intToComplexQuotient N (C.d p i j) *
        ∑ k : Fin (C.dim (p + 2)), intToComplexQuotient N (C.d (p + 1) j k) * x k) = 0
    funext i
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul]
    have h0 : ∑ j : Fin (C.dim (p + 1)), intToComplexQuotient N (C.d p i j) *
        intToComplexQuotient N (C.d (p + 1) j k) = 0 := by
      have := congrArg (fun M => intToComplexQuotient N (M i k)) (C.d_mul_d p)
      simpa [Matrix.mul_apply, map_sum, map_mul] using this
    rw [h0, zero_mul]

/-- The algebraic homology `H_p(C ⊗_{ℤ[Γ]} ℂ[Γ / N]) = ker d_{p-1} / im d_p`. -/
def IntGroupRingChainComplex.quotientHomology (C : IntGroupRingChainComplex Γ)
    (N : Subgroup Γ) [N.Normal] (p : ℕ) : Type _ :=
  (C.quotientAlgCycles N p) ⧸
    ((C.quotientAlgBoundaries N p).comap (C.quotientAlgCycles N p).subtype)

instance (C : IntGroupRingChainComplex Γ) (N : Subgroup Γ) [N.Normal] (p : ℕ) :
    AddCommGroup (C.quotientHomology N p) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (C : IntGroupRingChainComplex Γ) (N : Subgroup Γ) [N.Normal] (p : ℕ) :
    Module ℂ (C.quotientHomology N p) :=
  inferInstanceAs (Module ℂ (_ ⧸ _))

/-- For a finite group `G`, the canonical `ℂ`-linear isomorphism `ℂ[G] ≃ₗ[ℂ] ℓ²(G)` sending
`single g 1 ↦ pointMass g`. -/
def monoidAlgebraEquivL2 {G : Type*} [Group G] [Fintype G] :
    MonoidAlgebra ℂ G ≃ₗ[ℂ] lp (fun _ : G => ℂ) 2 where
  toFun a := complexGroupRingToL2 a (pointMass 1)
  invFun f := ∑ g : G, MonoidAlgebra.single g (f g)
  left_inv a := by
    have heval : ∀ g : G, complexGroupRingToL2 a (pointMass 1) g = a.coeff g := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => intro g; simp
      | add u v hu hv =>
        intro g
        rw [map_add]
        change (complexGroupRingToL2 u (pointMass 1) + complexGroupRingToL2 v (pointMass 1)) g =
          (u + v).coeff g
        rw [lp.coeFn_add, Pi.add_apply, hu g, hv g]; simp
      | single h c =>
        intro g
        classical
        rw [complexGroupRingToL2_single]
        change c * leftTranslation h (pointMass 1) g = (MonoidAlgebra.single h c).coeff g
        rw [leftTranslation_pointMass, mul_one, pointMass_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        by_cases hgh : h = g
        · subst hgh; simp
        · simp [hgh, Ne.symm hgh]
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    change (∑ h : G, (Finsupp.single h (complexGroupRingToL2 a (pointMass 1) h)) g) = a.coeff g
    rw [Finset.sum_eq_single g]
    · simp [heval g]
    · intro h _ hh; simp [hh]
    · simp
  right_inv f := by
    ext k
    classical
    have hsum : complexGroupRingToL2 (∑ g : G, MonoidAlgebra.single g (f g)) (pointMass 1) =
        ∑ g : G, complexGroupRingToL2 (MonoidAlgebra.single g (f g)) (pointMass 1) := by
      rw [map_sum, sum_apply]
    change complexGroupRingToL2 (∑ g : G, MonoidAlgebra.single g (f g)) (pointMass 1) k = f k
    rw [hsum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [complexGroupRingToL2_single, pointMass_apply]
    · intro g _ hg; simp [complexGroupRingToL2_single, pointMass_apply, hg.symm]
    · simp
  map_add' a b := by simp
  map_smul' c a := by simp

private lemma monoidAlgebraEquivL2_mul {G : Type*} [Group G] [Fintype G]
    (a b : MonoidAlgebra ℂ G) :
    monoidAlgebraEquivL2 (a * b) = complexGroupRingToL2 a (monoidAlgebraEquivL2 b) := by
  simp [monoidAlgebraEquivL2, map_mul, mul_apply_eq_comp]

private lemma quotientAlgDiff_finrank_ker
    (C : IntGroupRingChainComplex Γ) (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] (p : ℕ) :
    Module.finrank ℂ (LinearMap.ker (C.quotientAlgDiff N p)) =
      Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d p))).ker := by
  let e1 : (Fin (C.dim (p + 1)) → MonoidAlgebra ℂ (Γ ⧸ N)) ≃ₗ[ℂ] l2Vec (Γ ⧸ N) (C.dim (p + 1)) :=
    (LinearEquiv.piCongrRight fun _ => monoidAlgebraEquivL2).trans
      (PiLp.continuousLinearEquiv 2 ℂ
        (fun _ : Fin (C.dim (p + 1)) => lp (fun _ : Γ ⧸ N => ℂ) 2)).symm.toLinearEquiv
  let e0 : (Fin (C.dim p) → MonoidAlgebra ℂ (Γ ⧸ N)) ≃ₗ[ℂ] l2Vec (Γ ⧸ N) (C.dim p) :=
    (LinearEquiv.piCongrRight fun _ => monoidAlgebraEquivL2).trans
      (PiLp.continuousLinearEquiv 2 ℂ
        (fun _ : Fin (C.dim p) => lp (fun _ : Γ ⧸ N => ℂ) 2)).symm.toLinearEquiv
  have hinter : ∀ x, e0 (C.quotientAlgDiff N p x) = matrixToL2 (quotientMatrix N (C.d p)) (e1 x) := by
    intro x
    ext i g
    have hl : e0 (C.quotientAlgDiff N p x) i g =
        (∑ j : Fin (C.dim (p + 1)),
          complexGroupRingToL2 (intToComplexQuotient N (C.d p i j))
            (monoidAlgebraEquivL2 (x j))) g := by
      have h0 : e0 (C.quotientAlgDiff N p x) i =
          monoidAlgebraEquivL2
            (∑ j : Fin (C.dim (p + 1)), intToComplexQuotient N (C.d p i j) * x j) := rfl
      rw [h0, map_sum]
      exact congrArg (fun f : lp (fun _ : Γ ⧸ N => ℂ) 2 => f g)
        (Finset.sum_congr rfl fun j _ => monoidAlgebraEquivL2_mul _ _)
    have hr : matrixToL2 (quotientMatrix N (C.d p)) (e1 x) i g =
        (∑ j : Fin (C.dim (p + 1)),
          intGroupRingToL2 (quotientMatrix N (C.d p) i j) (monoidAlgebraEquivL2 (x j))) g := by
      simp only [matrixToL2, sum_apply, ContinuousLinearMap.comp_apply, coordProj_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [WithLp.ofLp_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply,
          lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [e1]
      · intro i' _ hi'
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ => by simp [hi'.symm]
      · simp
    rw [hl, hr]
    rfl
  have hmap : (LinearMap.ker (C.quotientAlgDiff N p)).map e1.toLinearMap =
      (matrixToL2 (quotientMatrix N (C.d p))).ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change matrixToL2 (quotientMatrix N (C.d p)) (e1 x) = 0
      rw [← hinter, show C.quotientAlgDiff N p x = 0 from hx, map_zero]
    · intro hy
      refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
      change C.quotientAlgDiff N p (e1.symm y) = 0
      apply e0.injective
      rw [hinter, e1.apply_symm_apply, map_zero]
      exact hy
  rw [← hmap]
  exact (Submodule.equivMapOfInjective e1.toLinearMap e1.injective
    (LinearMap.ker (C.quotientAlgDiff N p))).finrank_eq

private lemma finite_l2_of_fintype (G : Type*) [Group G] [Fintype G] :
    FiniteDimensional ℂ (lp (fun _ : G => ℂ) 2) := by
  have : FiniteDimensional ℂ (l2Vec G 1) := Module.Finite.of_basis (stdONB (G := G) 1).toBasis
  exact Module.Finite.equiv
    (((LinearEquiv.funUnique (Fin 1) ℂ (lp (fun _ : G => ℂ) 2)).symm.trans
      (PiLp.continuousLinearEquiv 2 ℂ _).symm.toLinearEquiv).symm)

private lemma quotientHomology_finrank_formula (C : IntGroupRingChainComplex Γ)
    (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)] (p : ℕ) :
    (Module.finrank ℂ (C.quotientHomology N p) : ℝ) / (N.index : ℝ) =
      match p with
      | 0 =>
        (Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d 0))).ker : ℝ) / (N.index : ℝ) +
          (C.dim 0 : ℝ) - (C.dim 1 : ℝ)
      | q + 1 =>
        (Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d q))).ker : ℝ) / (N.index : ℝ) +
          (Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d (q + 1)))).ker : ℝ) / (N.index : ℝ) -
          (C.dim (q + 2) : ℝ) := by
  let _ : Fintype (Γ ⧸ N) := Fintype.ofFinite (Γ ⧸ N)
  have : FiniteDimensional ℂ (lp (fun _ : Γ ⧸ N => ℂ) 2) := finite_l2_of_fintype (Γ ⧸ N)
  have _ : FiniteDimensional ℂ (MonoidAlgebra ℂ (Γ ⧸ N)) :=
    Module.Finite.equiv (monoidAlgebraEquivL2 (G := Γ ⧸ N)).symm
  have hfin_space : ∀ r : ℕ,
      Module.finrank ℂ (Fin (C.dim r) → MonoidAlgebra ℂ (Γ ⧸ N)) = C.dim r * N.index := by
    intro r
    have hdimG : Module.finrank ℂ (MonoidAlgebra ℂ (Γ ⧸ N)) = N.index := by
      rw [(monoidAlgebraEquivL2 (G := Γ ⧸ N)).finrank_eq]
      have h1 : Module.finrank ℂ (lp (fun _ : Γ ⧸ N => ℂ) 2) =
          Module.finrank ℂ (l2Vec (Γ ⧸ N) 1) :=
        ((LinearEquiv.funUnique (Fin 1) ℂ (lp (fun _ : Γ ⧸ N => ℂ) 2)).symm.trans
          (PiLp.continuousLinearEquiv 2 ℂ _).symm.toLinearEquiv).finrank_eq
      rw [h1, Module.finrank_eq_card_basis (stdONB (G := Γ ⧸ N) 1).toBasis, Fintype.card_prod,
        Fintype.card_fin, one_mul, Fintype.card_eq_nat_card]; rfl
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hdimG]
  have hquot_dim : Module.finrank ℂ (C.quotientHomology N p) +
      Module.finrank ℂ (C.quotientAlgBoundaries N p) =
      Module.finrank ℂ (C.quotientAlgCycles N p) := by
    have hadd := Submodule.finrank_quotient_add_finrank
      ((C.quotientAlgBoundaries N p).comap (C.quotientAlgCycles N p).subtype)
    have hmap_eq : ((C.quotientAlgBoundaries N p).comap (C.quotientAlgCycles N p).subtype).map
        (C.quotientAlgCycles N p).subtype = C.quotientAlgBoundaries N p := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr (C.quotientAlgBoundaries_le_cycles N p)
    have hcomap_dim :
        Module.finrank ℂ ((C.quotientAlgBoundaries N p).comap (C.quotientAlgCycles N p).subtype) =
        Module.finrank ℂ (C.quotientAlgBoundaries N p) := by
      have he := (Submodule.equivMapOfInjective (C.quotientAlgCycles N p).subtype
        (C.quotientAlgCycles N p).subtype_injective
        ((C.quotientAlgBoundaries N p).comap (C.quotientAlgCycles N p).subtype)).finrank_eq
      rwa [hmap_eq] at he
    rw [hcomap_dim] at hadd
    exact hadd
  have hrn : ∀ r : ℕ,
      Module.finrank ℂ (C.quotientAlgBoundaries N r) +
        Module.finrank ℂ (LinearMap.ker (C.quotientAlgDiff N r)) = C.dim (r + 1) * N.index := by
    intro r
    have h := LinearMap.finrank_range_add_finrank_ker (C.quotientAlgDiff N r)
    rw [hfin_space (r + 1)] at h
    exact h
  have hidx_pos : (0 : ℝ) < N.index := by
    rw [Subgroup.index]
    exact Nat.cast_pos.mpr (by rw [← Fintype.card_eq_nat_card]; exact Fintype.card_pos)
  cases p with
  | zero =>
    have htop : Module.finrank ℂ (C.quotientAlgCycles N 0) = C.dim 0 * N.index := by
      change Module.finrank ℂ (⊤ : Submodule ℂ _) = _
      rw [finrank_top, hfin_space 0]
    have hker0 := quotientAlgDiff_finrank_ker C N 0
    have hnat : (Module.finrank ℂ (C.quotientHomology N 0) : ℝ) +
        (C.dim 1 : ℝ) * (N.index : ℝ) =
        (Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d 0))).ker : ℝ) +
          (C.dim 0 : ℝ) * (N.index : ℝ) := by
      have h1 := hquot_dim
      have h2 := hrn 0
      rw [htop] at h1
      rw [hker0] at h2
      have hnat' : Module.finrank ℂ (C.quotientHomology N 0) + C.dim 1 * N.index =
          Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d 0))).ker + C.dim 0 * N.index := by
        have h1' : Module.finrank ℂ (C.quotientHomology N 0) +
            Module.finrank ℂ (C.quotientAlgBoundaries N 0) = C.dim 0 * N.index := h1
        have h2' : Module.finrank ℂ (C.quotientAlgBoundaries N 0) +
            Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d 0))).ker = C.dim 1 * N.index := h2
        omega
      exact_mod_cast hnat'
    field_simp
    linarith
  | succ q =>
    have hkerq := quotientAlgDiff_finrank_ker C N q
    have hkerq1 := quotientAlgDiff_finrank_ker C N (q + 1)
    have hnat : (Module.finrank ℂ (C.quotientHomology N (q + 1)) : ℝ) +
        (C.dim (q + 2) : ℝ) * (N.index : ℝ) =
        (Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d q))).ker : ℝ) +
          (Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d (q + 1)))).ker : ℝ) := by
      have h1 := hquot_dim
      have h2 := hrn (q + 1)
      change Module.finrank ℂ (C.quotientHomology N (q + 1)) +
        Module.finrank ℂ (C.quotientAlgBoundaries N (q + 1)) =
        Module.finrank ℂ (LinearMap.ker (C.quotientAlgDiff N q)) at h1
      rw [hkerq] at h1
      rw [hkerq1] at h2
      have hnat' : Module.finrank ℂ (C.quotientHomology N (q + 1)) + C.dim (q + 2) * N.index =
          Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d q))).ker +
            Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d (q + 1)))).ker := by
        have h1' : Module.finrank ℂ (C.quotientHomology N (q + 1)) +
            Module.finrank ℂ (C.quotientAlgBoundaries N (q + 1)) =
            Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d q))).ker := h1
        have h2' : Module.finrank ℂ (C.quotientAlgBoundaries N (q + 1)) +
            Module.finrank ℂ (matrixToL2 (quotientMatrix N (C.d (q + 1)))).ker =
            C.dim (q + 2) * N.index := h2
        omega
      exact_mod_cast hnat'
    field_simp
    linarith

private lemma l2Betti_formula (C : IntGroupRingChainComplex Γ) (p : ℕ) :
    C.toL2ChainComplex.l2Betti p =
      match p with
      | 0 => l2Dim (matrixToL2 (C.d 0)).ker + (C.dim 0 : ℝ) - (C.dim 1 : ℝ)
      | q + 1 => l2Dim (matrixToL2 (C.d q)).ker + l2Dim (matrixToL2 (C.d (q + 1))).ker -
          (C.dim (q + 2) : ℝ) := by
  cases p with
  | zero =>
    have hb := C.toL2ChainComplex.l2Betti_add_boundaries_zero
    have hrn := l2Dim_ker_add_range (C.toL2ChainComplex.d_equiv 0)
    have hcl : l2Dim (C.toL2ChainComplex.boundaries 0) = l2Dim (C.toL2ChainComplex.d 0).range :=
      l2Dim_topologicalClosure _
    change C.toL2ChainComplex.l2Betti 0 = l2Dim (C.toL2ChainComplex.d 0).ker +
      (C.toL2ChainComplex.dim 0 : ℝ) - (C.toL2ChainComplex.dim 1 : ℝ)
    linarith
  | succ q =>
    have hb := C.toL2ChainComplex.l2Betti_add_boundaries_succ q
    have hrn1 := l2Dim_ker_add_range (C.toL2ChainComplex.d_equiv q)
    have hrn2 := l2Dim_ker_add_range (C.toL2ChainComplex.d_equiv (q + 1))
    have hcl1 : l2Dim (C.toL2ChainComplex.boundaries q) = l2Dim (C.toL2ChainComplex.d q).range :=
      l2Dim_topologicalClosure _
    have hcl2 : l2Dim (C.toL2ChainComplex.boundaries (q + 1)) =
        l2Dim (C.toL2ChainComplex.d (q + 1)).range :=
      l2Dim_topologicalClosure _
    change C.toL2ChainComplex.l2Betti (q + 1) = l2Dim (C.toL2ChainComplex.d q).ker +
      l2Dim (C.toL2ChainComplex.d (q + 1)).ker - (C.toL2ChainComplex.dim (q + 2) : ℝ)
    linarith

/-- **Lück's Approximation Theorem for `L²`-Betti numbers** (Lück 1994, Theorem 0.1). For any
free finite-type `ℤ[Γ]`-chain complex `C`, residual chain `N`, and degree `p : ℕ`,
`lim_{k → ∞} dim_ℂ H_p(C ⊗_{ℤ[Γ]} ℂ[Γ / Γ_k]) / [Γ : Γ_k] = b_p^{(2)}(C; Γ)`. -/
theorem luck_approximation_l2Betti {N : ℕ → Subgroup Γ} (hN : IsResidualChain N)
    (C : IntGroupRingChainComplex Γ) (p : ℕ) :
    Tendsto (fun k =>
        letI := hN.normal k
        (Module.finrank ℂ (C.quotientHomology (N k) p) : ℝ) / ((N k).index : ℝ))
      atTop (nhds (C.toL2ChainComplex.l2Betti p)) := by
  have heq : (fun k =>
      letI := hN.normal k
      (Module.finrank ℂ (C.quotientHomology (N k) p) : ℝ) / ((N k).index : ℝ)) =
    fun k =>
      letI := hN.normal k
      match p with
      | 0 =>
        (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) (C.d 0))).ker : ℝ) /
            ((N k).index : ℝ) + (C.dim 0 : ℝ) - (C.dim 1 : ℝ)
      | q + 1 =>
        (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) (C.d q))).ker : ℝ) /
            ((N k).index : ℝ) +
          (Module.finrank ℂ (matrixToL2 (quotientMatrix (N k) (C.d (q + 1)))).ker : ℝ) /
            ((N k).index : ℝ) - (C.dim (q + 2) : ℝ) := by
    ext k
    let := hN.normal k
    let := hN.finite_quotient k
    exact quotientHomology_finrank_formula C (N k) p
  rw [heq, l2Betti_formula]
  cases p with
  | zero =>
    exact ((luck_approximation_matrix hN (C.d 0)).add_const (C.dim 0 : ℝ)).sub_const (C.dim 1 : ℝ)
  | succ q =>
    exact ((luck_approximation_matrix hN (C.d q)).add
      (luck_approximation_matrix hN (C.d (q + 1)))).sub_const (C.dim (q + 2) : ℝ)

end GroupRingAction

/-! ### Concrete non-vacuous witnesses for `Γ = Multiplicative ℤ` -/

section IntWitnesses

/-- The subgroup `2^k ℤ` inside `Multiplicative ℤ`. -/
def twoPowSubgroup (k : ℕ) : Subgroup (Multiplicative ℤ) where
  carrier := {g | ((2 ^ k : ℕ) : ℤ) ∣ Multiplicative.toAdd g}
  one_mem' := dvd_zero _
  mul_mem' {a b} ha hb := by
    change ((2 ^ k : ℕ) : ℤ) ∣ Multiplicative.toAdd a + Multiplicative.toAdd b
    exact dvd_add ha hb
  inv_mem' {a} ha := by
    change ((2 ^ k : ℕ) : ℤ) ∣ -Multiplicative.toAdd a
    exact dvd_neg.mpr ha

/-- The quotient `Multiplicative ℤ ⧸ twoPowSubgroup k` is isomorphic to `Multiplicative (ZMod (2^k))`. -/
def quotientTwoPowEquiv (k : ℕ) :
    (Multiplicative ℤ ⧸ twoPowSubgroup k) ≃* Multiplicative (ZMod (2 ^ k)) := by
  let f : Multiplicative ℤ →* Multiplicative (ZMod (2 ^ k)) :=
    { toFun := fun g => Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod (2 ^ k))
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hker : f.ker = twoPowSubgroup k := by
    ext g
    change Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod (2 ^ k)) = 1 ↔
      ((2 ^ k : ℕ) : ℤ) ∣ Multiplicative.toAdd g
    rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    exact ⟨Multiplicative.ofAdd n, by simp [f, hn]⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

theorem index_twoPowSubgroup (k : ℕ) : (twoPowSubgroup k).index = 2 ^ k := by
  rw [Subgroup.index, Nat.card_congr (quotientTwoPowEquiv k).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (2 ^ k)) ≃ ZMod (2 ^ k)),
    ZMod.card]

theorem isResidualChain_twoPowSubgroup : IsResidualChain twoPowSubgroup where
  normal _ := inferInstance
  finite_quotient k := Finite.of_equiv _ (quotientTwoPowEquiv k).symm.toEquiv
  antitone a b hab g hg := by
    change ((2 ^ a : ℕ) : ℤ) ∣ Multiplicative.toAdd g
    have hdvd : ((2 ^ a : ℕ) : ℤ) ∣ ((2 ^ b : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hab
    exact hdvd.trans hg
  iInter_eq_bot := by
    ext g
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : Multiplicative.toAdd g = 0 := by
        by_contra hne
        have hpos : 0 < (Multiplicative.toAdd g).natAbs := Int.natAbs_pos.mpr hne
        have hk : 2 ^ (Multiplicative.toAdd g).natAbs ∣ (Multiplicative.toAdd g).natAbs := by
          exact_mod_cast Int.natAbs_dvd_natAbs.mpr (h (Multiplicative.toAdd g).natAbs)
        have hle : 2 ^ (Multiplicative.toAdd g).natAbs ≤ (Multiplicative.toAdd g).natAbs :=
          Nat.le_of_dvd hpos hk
        exact (Nat.lt_two_pow_self (n := (Multiplicative.toAdd g).natAbs)).not_ge hle
      exact Multiplicative.toAdd.injective h0
    · intro h k
      rw [h]
      exact (twoPowSubgroup k).one_mem

/-- The `1 × 1` matrix `(1 - t)` over `ℤ[ℤ]`. -/
def intOneSubGen : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ (Multiplicative ℤ)) :=
  Matrix.of fun _ _ => 1 - MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1

private lemma ker_intOneSubGen_quotient_eq_invariants (k : ℕ) :
    (matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen)).ker =
      l2InvariantsVec (Multiplicative ℤ ⧸ twoPowSubgroup k) := by
  let Q := Multiplicative ℤ ⧸ twoPowSubgroup k
  let tk : Q := QuotientGroup.mk' (twoPowSubgroup k) (Multiplicative.ofAdd (1 : ℤ))
  have hgen : Subgroup.closure ({tk} : Set Q) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hpow : tk ^ (Multiplicative.toAdd g) = QuotientGroup.mk g := by
      change (QuotientGroup.mk' (twoPowSubgroup k) (Multiplicative.ofAdd (1 : ℤ))) ^
          (Multiplicative.toAdd g) = QuotientGroup.mk' (twoPowSubgroup k) g
      rw [← map_zpow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
    rw [← hpow]
    exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton tk)) _
  have hop : ∀ x : l2Vec Q 1,
      matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen) x 0 =
        (1 - leftTranslation tk) (x 0) := by
    intro x
    ext q
    simp only [matrixToL2, Fin.sum_univ_one, ContinuousLinearMap.comp_apply,
      coordProj_apply, coordIncl_apply, Pi.single_eq_same, quotientMatrix, Matrix.map_apply,
      intOneSubGen, Matrix.of_apply, map_sub, map_one, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, intGroupRingToL2_single, Int.cast_one, one_smul]
    rfl
  ext x
  constructor
  · intro hx
    have hfix : leftTranslation tk (x 0) = x 0 := by
      have h0 : (1 - leftTranslation tk) (x 0) = 0 := by
        rw [← hop x]
        exact congrArg (fun y : l2Vec Q 1 => y 0) (show matrixToL2 _ x = 0 from hx)
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h0
      exact h0.symm
    let stab : Subgroup Q :=
      { carrier := {q | leftTranslation q (x 0) = x 0}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change leftTranslation (a * b) (x 0) = x 0
          rw [leftTranslation_mul, mul_apply_eq_comp, hb, ha]
        inv_mem' := fun {a} ha => by
          change leftTranslation a⁻¹ (x 0) = x 0
          have h := congrArg (leftTranslation a⁻¹) ha
          rw [← mul_apply_eq_comp, ← leftTranslation_mul, inv_mul_cancel, leftTranslation_one,
            one_apply_eq_self] at h
          exact h.symm }
    have hle : Subgroup.closure ({tk} : Set Q) ≤ stab :=
      (Subgroup.closure_le stab).mpr (Set.singleton_subset_iff.mpr hfix)
    intro q
    exact hle (by rw [hgen]; trivial)
  · intro hx
    ext i q
    fin_cases i
    change matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen) x 0 q = 0
    rw [hop x, sub_apply, one_apply_eq_self, hx tk, sub_self]
    rfl

theorem finrank_ker_intOneSubGen_quotient (k : ℕ) :
    Module.finrank ℂ (matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen)).ker = 1 := by
  let _ : Finite (Multiplicative ℤ ⧸ twoPowSubgroup k) :=
    isResidualChain_twoPowSubgroup.finite_quotient k
  let _ : Fintype (Multiplicative ℤ ⧸ twoPowSubgroup k) :=
    Fintype.ofFinite (Multiplicative ℤ ⧸ twoPowSubgroup k)
  rw [ker_intOneSubGen_quotient_eq_invariants]
  have h1 := l2Dim_l2InvariantsVec (Γ := Multiplicative ℤ ⧸ twoPowSubgroup k)
  simp only [show Finite (Multiplicative ℤ ⧸ twoPowSubgroup k) from inferInstance,
    ↓reduceIte] at h1
  have h2 := l2Dim_eq_finrank_div_card
    (isL2Module_l2InvariantsVec (Γ := Multiplicative ℤ ⧸ twoPowSubgroup k))
  rw [Fintype.card_eq_nat_card] at h2
  have hpos : (0 : ℝ) < Nat.card (Multiplicative ℤ ⧸ twoPowSubgroup k) :=
    Nat.cast_pos.mpr (by rw [← Fintype.card_eq_nat_card]; exact Fintype.card_pos)
  have heq : (Module.finrank ℂ (l2InvariantsVec (Multiplicative ℤ ⧸ twoPowSubgroup k)) : ℝ) = 1 := by
    have := h2.symm.trans h1
    field_simp at this
    exact this
  exact_mod_cast heq

/-- **Witness 1 (`A = 1 - t ∈ M_{1×1}(ℤ[ℤ])`).** The normalized finite-quotient kernel dimensions
equal `1 / 2^k → 0`, yielding `dim_{L(ℤ)}(ker(1 - t)) = 0` via Lück's approximation theorem. -/
theorem luck_witness_one_sub_gen :
    (∀ k, (Module.finrank ℂ (matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen)).ker : ℝ) /
      ((twoPowSubgroup k).index : ℝ) = (1 : ℝ) / (2 : ℝ) ^ k) ∧
    l2Dim (matrixToL2 intOneSubGen).ker = 0 := by
  have hratio : ∀ k,
      (Module.finrank ℂ (matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen)).ker : ℝ) /
        ((twoPowSubgroup k).index : ℝ) = (1 : ℝ) / (2 : ℝ) ^ k := by
    intro k
    rw [finrank_ker_intOneSubGen_quotient k, index_twoPowSubgroup k]
    push_cast; rfl
  refine ⟨hratio, ?_⟩
  have hlim1 := luck_approximation_matrix isResidualChain_twoPowSubgroup intOneSubGen
  have hlim2 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) atTop (nhds 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)
  have hlim1' : Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) atTop
      (nhds (l2Dim (matrixToL2 intOneSubGen).ker)) :=
    hlim1.congr fun k => hratio k
  exact tendsto_nhds_unique hlim1' hlim2

/-- The rectangular `1 × 2` matrix `(1 - t, 0)` over `ℤ[ℤ]`. -/
def intRectOneSubGen : Matrix (Fin 1) (Fin 2) (MonoidAlgebra ℤ (Multiplicative ℤ)) :=
  Matrix.of fun _ j => if j = 0 then 1 - MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 else 0

/-- **Witness 2 (rectangular, nonzero limit: `A = (1 - t, 0) ∈ M_{1×2}(ℤ[ℤ])`).** The normalized
finite-quotient kernel dimensions equal `1 + 1 / 2^k → 1`, yielding `dim_{L(ℤ)}(ker A) = 1`. -/
theorem luck_witness_rect_one_sub_gen :
    (∀ k, (Module.finrank ℂ (matrixToL2 (quotientMatrix (twoPowSubgroup k) intRectOneSubGen)).ker : ℝ) /
      ((twoPowSubgroup k).index : ℝ) = 1 + (1 : ℝ) / (2 : ℝ) ^ k) ∧
    l2Dim (matrixToL2 intRectOneSubGen).ker = 1 := by
  have hratio : ∀ k,
      (Module.finrank ℂ (matrixToL2 (quotientMatrix (twoPowSubgroup k) intRectOneSubGen)).ker : ℝ) /
        ((twoPowSubgroup k).index : ℝ) = 1 + (1 : ℝ) / (2 : ℝ) ^ k := by
    intro k
    let Q := Multiplicative ℤ ⧸ twoPowSubgroup k
    let _ : Finite Q := isResidualChain_twoPowSubgroup.finite_quotient k
    let _ : Fintype Q := Fintype.ofFinite Q
    let e : ((matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen)).ker ×
        lp (fun _ : Q => ℂ) 2) ≃ₗ[ℂ]
        (matrixToL2 (quotientMatrix (twoPowSubgroup k) intRectOneSubGen)).ker :=
      { toFun := fun ⟨x, f⟩ =>
          ⟨WithLp.toLp 2 ![x.1 0, f], by
            ext i q
            fin_cases i
            change matrixToL2 (quotientMatrix (twoPowSubgroup k) intRectOneSubGen)
              (WithLp.toLp 2 ![x.1 0, f]) 0 q = 0
            have hx0 := congrArg (fun y : l2Vec Q 1 => y 0 q) (show matrixToL2 _ x.1 = 0 from x.2)
            simpa [matrixToL2, Fin.sum_univ_two, Fin.sum_univ_one,
              ContinuousLinearMap.comp_apply, quotientMatrix, intRectOneSubGen,
              intOneSubGen] using hx0⟩
        invFun := fun y =>
          (⟨WithLp.toLp 2 ![y.1 0], by
            ext i q
            fin_cases i
            change matrixToL2 (quotientMatrix (twoPowSubgroup k) intOneSubGen)
              (WithLp.toLp 2 ![y.1 0]) 0 q = 0
            have hy0 := congrArg (fun z : l2Vec Q 1 => z 0 q) (show matrixToL2 _ y.1 = 0 from y.2)
            simpa [matrixToL2, Fin.sum_univ_two, Fin.sum_univ_one,
              ContinuousLinearMap.comp_apply, quotientMatrix, intRectOneSubGen,
              intOneSubGen] using hy0⟩, y.1 1)
        left_inv := fun ⟨x, f⟩ => by
          apply Prod.ext
          · apply Subtype.ext; ext i q; fin_cases i; rfl
          · rfl
        right_inv := fun y => by
          apply Subtype.ext; ext i q; fin_cases i <;> rfl
        map_add' := fun _ _ => by apply Subtype.ext; ext i q; fin_cases i <;> rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext i q; fin_cases i <;> rfl }
    have hdimG : Module.finrank ℂ (lp (fun _ : Q => ℂ) 2) = 2 ^ k := by
      have h1 : Module.finrank ℂ (lp (fun _ : Q => ℂ) 2) = Module.finrank ℂ (l2Vec Q 1) :=
        ((LinearEquiv.funUnique (Fin 1) ℂ (lp (fun _ : Q => ℂ) 2)).symm.trans
          (PiLp.continuousLinearEquiv 2 ℂ _).symm.toLinearEquiv).finrank_eq
      rw [h1, Module.finrank_eq_card_basis (stdONB (G := Q) 1).toBasis, Fintype.card_prod,
        Fintype.card_fin, one_mul, Fintype.card_eq_nat_card]
      exact index_twoPowSubgroup k
    have : FiniteDimensional ℂ (l2Vec Q 1) := Module.Finite.of_basis (stdONB (G := Q) 1).toBasis
    have : FiniteDimensional ℂ (lp (fun _ : Q => ℂ) 2) := finite_l2_of_fintype Q
    have hker : Module.finrank ℂ
        (matrixToL2 (quotientMatrix (twoPowSubgroup k) intRectOneSubGen)).ker = 1 + 2 ^ k := by
      rw [← e.finrank_eq, Module.finrank_prod, finrank_ker_intOneSubGen_quotient k, hdimG]
    rw [hker, index_twoPowSubgroup k]
    push_cast
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hratio, ?_⟩
  have hlim1 := luck_approximation_matrix isResidualChain_twoPowSubgroup intRectOneSubGen
  have hlim2 : Tendsto (fun k : ℕ => 1 + (1 : ℝ) / (2 : ℝ) ^ k) atTop (nhds 1) := by
    have hz : Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) atTop (nhds 0) := by
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)
    simpa using hz.const_add 1
  exact tendsto_nhds_unique (hlim1.congr fun k => hratio k) hlim2

/-- The cellular `ℤ[ℤ]`-chain complex of `ℝ = S¹~`: `0 → ℤ[ℤ] --(1-t)--> ℤ[ℤ] → 0`. -/
def intCircleComplex : IntGroupRingChainComplex (Multiplicative ℤ) where
  dim
    | 0 => 1
    | 1 => 1
    | _ + 2 => 0
  d
    | 0 => intOneSubGen
    | _ + 1 => 0
  d_mul_d
    | _ => by simp

/-- **Witness 3 (`L²`-Betti convergence for `intCircleComplex`).** Both `b_0^{(2)}` and `b_1^{(2)}`
vanish, and the finite-quotient normalized Betti numbers equal `1 / 2^k → 0`. -/
theorem luck_witness_circle_complex :
    (∀ k, (Module.finrank ℂ (intCircleComplex.quotientHomology (twoPowSubgroup k) 0) : ℝ) /
      ((twoPowSubgroup k).index : ℝ) = (1 : ℝ) / (2 : ℝ) ^ k) ∧
    (∀ k, (Module.finrank ℂ (intCircleComplex.quotientHomology (twoPowSubgroup k) 1) : ℝ) /
      ((twoPowSubgroup k).index : ℝ) = (1 : ℝ) / (2 : ℝ) ^ k) ∧
    intCircleComplex.toL2ChainComplex.l2Betti 0 = 0 ∧
    intCircleComplex.toL2ChainComplex.l2Betti 1 = 0 := by
  have h0 : ∀ k, (Module.finrank ℂ (intCircleComplex.quotientHomology (twoPowSubgroup k) 0) : ℝ) /
      ((twoPowSubgroup k).index : ℝ) = (1 : ℝ) / (2 : ℝ) ^ k := by
    intro k
    let _ : Finite (Multiplicative ℤ ⧸ twoPowSubgroup k) :=
      isResidualChain_twoPowSubgroup.finite_quotient k
    rw [quotientHomology_finrank_formula intCircleComplex (twoPowSubgroup k) 0]
    have hker0 : Module.finrank ℂ
        (matrixToL2 (quotientMatrix (twoPowSubgroup k) (intCircleComplex.d 0))).ker = 1 :=
      finrank_ker_intOneSubGen_quotient k
    dsimp only
    rw [hker0, index_twoPowSubgroup k, show intCircleComplex.dim 0 = 1 from rfl,
      show intCircleComplex.dim 1 = 1 from rfl]
    push_cast; ring
  have h1 : ∀ k, (Module.finrank ℂ (intCircleComplex.quotientHomology (twoPowSubgroup k) 1) : ℝ) /
      ((twoPowSubgroup k).index : ℝ) = (1 : ℝ) / (2 : ℝ) ^ k := by
    intro k
    let _ : Finite (Multiplicative ℤ ⧸ twoPowSubgroup k) :=
      isResidualChain_twoPowSubgroup.finite_quotient k
    rw [quotientHomology_finrank_formula intCircleComplex (twoPowSubgroup k) 1]
    have hker0 : Module.finrank ℂ
        (matrixToL2 (quotientMatrix (twoPowSubgroup k) (intCircleComplex.d 0))).ker = 1 :=
      finrank_ker_intOneSubGen_quotient k
    have hd1 : (matrixToL2 (quotientMatrix (twoPowSubgroup k) (intCircleComplex.d 1))).ker = ⊥ := by
      ext x
      constructor
      · intro _; ext i; exact (Nat.not_lt_zero _ i.isLt).elim
      · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact Submodule.zero_mem _
    dsimp only
    rw [hker0, hd1, finrank_bot, index_twoPowSubgroup k,
      show intCircleComplex.dim (0 + 2) = 0 from rfl]
    push_cast; ring
  have hlim0 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) atTop (nhds 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)
  have hb0 : intCircleComplex.toL2ChainComplex.l2Betti 0 = 0 :=
    tendsto_nhds_unique
      ((luck_approximation_l2Betti isResidualChain_twoPowSubgroup intCircleComplex 0).congr h0)
      hlim0
  have hb1 : intCircleComplex.toL2ChainComplex.l2Betti 1 = 0 :=
    tendsto_nhds_unique
      ((luck_approximation_l2Betti isResidualChain_twoPowSubgroup intCircleComplex 1).congr h1)
      hlim0
  exact ⟨h0, h1, hb0, hb1⟩

end IntWitnesses

end TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants
