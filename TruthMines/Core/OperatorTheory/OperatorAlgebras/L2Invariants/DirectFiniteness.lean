module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants.Dimension
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Star.SelfAdjoint

/-!
# Kaplansky trace bounds and direct finiteness for `L(Γ)` and `ℂ[Γ]`

Using the faithful trace and Murray–von Neumann dimension on `M_n(L(Γ))`, we prove:

* For any `Γ`-equivariant orthogonal projection `p : l2Vec Γ n →L[ℂ] l2Vec Γ n`
  (`IsStarProjection p`): `0 ≤ matrixTrace n p ≤ n`, `matrixTrace n p = 0 ↔ p = 0`, and
  `matrixTrace n p = n ↔ p = 1`.
* For any orthogonal projection `p ∈ L(Γ)`: `0 ≤ (groupTrace p).re ≤ 1`,
  `(groupTrace p).im = 0`, `groupTrace p = 0 ↔ p = 0`, and `groupTrace p = 1 ↔ p = 1`.
* **Stable / direct finiteness of `L(Γ)`:** for `Γ`-equivariant bounded operators
  `S, T : l2Vec Γ n →L[ℂ] l2Vec Γ n`, `S ∘L T = 1 → T ∘L S = 1`, and for `a, b ∈ L(Γ)`,
  `a * b = 1 → b * a = 1`.
* **Kaplansky's direct finiteness theorem for `ℂ[Γ]`:** for any discrete group `Γ` and
  `a, b : MonoidAlgebra ℂ Γ`, `a * b = 1 → b * a = 1`.

## References

* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Section 1.1.
* I. Kaplansky, *Fields and Rings*, Part III (direct finiteness of group algebras).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ComplexOrder

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants

open TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {Γ : Type*} [Group Γ]

/-! ### Projection trace bounds in `M_n(L(Γ))` and `L(Γ)` -/

omit [Group Γ] in
private lemma range_isClosed_and_starProjection_eq {n : ℕ}
    {p : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hp : IsStarProjection p) :
    IsClosed (p.range : Set (l2Vec Γ n)) ∧
      ∀ (_ : p.range.HasOrthogonalProjection), p.range.starProjection = p := by
  have hcl : IsClosed (p.range : Set (l2Vec Γ n)) := by
    have hset : (p.range : Set (l2Vec Γ n)) = ((1 - p).ker : Set (l2Vec Γ n)) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        change p y - p (p y) = 0
        have hid := congrArg (fun R => R y) hp.isIdempotentElem
        change p (p y) = p y at hid
        rw [hid, sub_self]
      · intro hx
        change x - p x = 0 at hx
        exact ⟨x, (sub_eq_zero.mp hx).symm⟩
    rw [hset]
    exact (1 - p).isClosed_ker
  refine ⟨hcl, fun _ => ContinuousLinearMap.ext fun x => ?_⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  have hsa : p.adjoint = p := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hp.isSelfAdjoint
  change ⟪x - p x, p y⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, hsa, map_sub]
  have hid := congrArg (fun R => R x) hp.isIdempotentElem
  change p (p x) = p x at hid
  rw [hid, sub_self, inner_zero_left]

/-- For a projection `p` on `ℓ²(Γ)^n`, `tr_n(p) = dim_{L(Γ)}(im p)`. -/
theorem matrixTrace_projection_eq_l2Dim_range {n : ℕ}
    {p : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hp : IsStarProjection p) :
    matrixTrace n p = l2Dim p.range := by
  obtain ⟨hcl, heq⟩ := range_isClosed_and_starProjection_eq hp
  let _ : CompleteSpace p.range := hcl.isComplete.completeSpace_coe
  let _ : p.range.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [l2Dim_eq_matrixTrace_starProjection p.range hcl, heq inferInstance]

theorem matrixTrace_projection_nonneg {n : ℕ}
    {p : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hp : IsStarProjection p) :
    0 ≤ matrixTrace n p := by
  rw [matrixTrace_projection_eq_l2Dim_range hp]
  exact l2Dim_nonneg _

theorem matrixTrace_projection_le {n : ℕ}
    {p : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hp : IsStarProjection p) :
    matrixTrace n p ≤ n := by
  rw [matrixTrace_projection_eq_l2Dim_range hp]
  exact l2Dim_le _

/-- **Kaplansky faithfulness for matrix projections.** For a `Γ`-equivariant projection `p`,
`tr_n(p) = 0 ↔ p = 0`. -/
theorem matrixTrace_projection_eq_zero_iff {n : ℕ}
    {p : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hp : IsStarProjection p) (hpeq : IsGammaEquiv p) :
    matrixTrace n p = 0 ↔ p = 0 := by
  obtain ⟨hcl, _⟩ := range_isClosed_and_starProjection_eq hp
  have hmod : IsL2Module p.range.topologicalClosure := IsL2Module.closure_range hpeq
  rw [matrixTrace_projection_eq_l2Dim_range hp, l2Dim_eq_zero_iff hmod]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : p x ∈ (⊥ : Submodule ℂ (l2Vec Γ n)) := h ▸ ⟨x, rfl⟩
    exact hx
  · intro h
    ext x
    simp [h]

/-- For a `Γ`-equivariant projection `p`, `tr_n(p) = n ↔ p = 1`. -/
theorem matrixTrace_projection_eq_nat_iff {n : ℕ}
    {p : l2Vec Γ n →L[ℂ] l2Vec Γ n} (hp : IsStarProjection p) (hpeq : IsGammaEquiv p) :
    matrixTrace n p = n ↔ p = 1 := by
  have hsub : IsStarProjection (1 - p) := hp.one_sub
  have hsub_eq : IsGammaEquiv (1 - p) := fun g => by
    simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hpeq g, isGammaEquiv_one g]
  have htr : matrixTrace n (1 - p) = n - matrixTrace n p := by
    have := matrixTrace_add n p (1 - p)
    rw [add_sub_cancel, matrixTrace_one] at this
    linarith
  have hiff : matrixTrace n p = n ↔ matrixTrace n (1 - p) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff, matrixTrace_projection_eq_zero_iff hsub hsub_eq, sub_eq_zero, eq_comm]

private def liftOne (a : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    l2Vec Γ 1 →L[ℂ] l2Vec Γ 1 :=
  coordIncl 1 0 ∘L a ∘L coordProj 1 0

private lemma liftOne_isGammaEquiv {a : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (ha : a ∈ groupVonNeumann Γ) : IsGammaEquiv (liftOne a) := by
  rw [isGammaEquiv_iff_entries_mem]
  intro i j
  fin_cases i
  fin_cases j
  have : entryCLM 0 0 (liftOne a) = a := by
    ext f g
    simp [liftOne, entryCLM]
  exact this.symm ▸ ha

omit [Group Γ] in
private lemma liftOne_isStarProjection {p : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hp : IsStarProjection p) : IsStarProjection (liftOne p) := by
  refine ⟨?_, ?_⟩
  · ext x i g
    fin_cases i
    have hid := congrArg (fun R => R (x 0) g) hp.isIdempotentElem
    simpa [liftOne, mul_apply_eq_comp] using hid
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    have hsa : p.adjoint = p := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact hp.isSelfAdjoint
    simp [liftOne, ContinuousLinearMap.adjoint_comp, hsa, ContinuousLinearMap.comp_assoc]

private lemma matrixTrace_liftOne (a : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :
    matrixTrace 1 (liftOne a) = (groupTrace a).re := by
  have : entryCLM 0 0 (liftOne a) = a := by
    ext f g
    simp [liftOne, entryCLM]
  simp [matrixTrace, this]

private lemma groupTrace_im_of_isStarProjection
    {p : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2} (hp : IsStarProjection p) :
    (groupTrace p).im = 0 := by
  have h : p = star p * p := by
    rw [hp.isSelfAdjoint.star_eq]
    exact hp.isIdempotentElem.symm
  rw [h]
  exact (RCLike.nonneg_iff.mp (groupTrace_star_mul_self_nonneg p)).2

/-- For a projection `p` on `ℓ²(Γ)`, `τ(p)` is real and satisfies `0 ≤ (groupTrace p).re ≤ 1`. -/
theorem groupTrace_projection_bounds
    {p : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2} (hp : IsStarProjection p) :
    0 ≤ (groupTrace p).re ∧ (groupTrace p).re ≤ 1 ∧ (groupTrace p).im = 0 := by
  have h := liftOne_isStarProjection hp
  rw [← matrixTrace_liftOne p]
  exact ⟨matrixTrace_projection_nonneg h, by simpa using matrixTrace_projection_le h,
    groupTrace_im_of_isStarProjection hp⟩

/-- **Kaplansky trace inequality (zero case).** A projection `p ∈ L(Γ)` has `τ(p) = 0 ↔ p = 0`. -/
theorem groupTrace_projection_eq_zero_iff
    {p : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hp : IsStarProjection p) (hmem : p ∈ groupVonNeumann Γ) :
    groupTrace p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hre : matrixTrace 1 (liftOne p) = 0 := by rw [matrixTrace_liftOne, h]; rfl
  have h0 : liftOne p = 0 :=
    (matrixTrace_projection_eq_zero_iff (liftOne_isStarProjection hp)
      (liftOne_isGammaEquiv hmem)).mp hre
  ext f g
  have := congrArg (fun R => R (coordIncl 1 0 f) 0 g) h0
  simpa [liftOne] using this

/-- **Kaplansky trace inequality (one case).** A projection `p ∈ L(Γ)` has `τ(p) = 1 ↔ p = 1`. -/
theorem groupTrace_projection_eq_one_iff
    {p : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hp : IsStarProjection p) (hmem : p ∈ groupVonNeumann Γ) :
    groupTrace p = 1 ↔ p = 1 := by
  have h1 : groupTrace (1 : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) = 1 := by
    rw [← leftTranslation_one, groupTrace_leftTranslation]; simp
  have hsub : groupTrace (1 - p) = 0 ↔ groupTrace p = 1 := by
    rw [map_sub, h1, sub_eq_zero, eq_comm]
  rw [← hsub, groupTrace_projection_eq_zero_iff hp.one_sub (sub_mem (one_mem _) hmem),
    sub_eq_zero, eq_comm]

/-! ### Direct and stable finiteness of `L(Γ)` and `ℂ[Γ]` -/

/-- **Stable finiteness of `L(Γ)`.** Every one-sided inverse among `Γ`-equivariant bounded
operators on `ℓ²(Γ)^n` is two-sided: `S ∘L T = 1 → T ∘L S = 1`. -/
theorem isGammaEquiv_direct_finite {n : ℕ}
    {S T : l2Vec Γ n →L[ℂ] l2Vec Γ n}
    (hS : IsGammaEquiv S) (hST : S ∘L T = 1) :
    T ∘L S = 1 := by
  have hrange : S.range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨T x, by simpa using congrArg (fun R => R x) hST⟩
  have hrn := l2Dim_ker_add_range hS
  rw [hrange, l2Dim_top] at hrn
  have hker0 : l2Dim S.ker = 0 := by linarith
  have hcl : S.ker.topologicalClosure = S.ker := S.isClosed_ker.submodule_topologicalClosure_eq
  have hker : S.ker = ⊥ :=
    (l2Dim_eq_zero_iff (by rw [hcl]; exact IsL2Module.ker hS)).mp hker0
  refine ContinuousLinearMap.ext fun x => ?_
  have hmem : T (S x) - x ∈ S.ker := by
    change S (T (S x) - x) = 0
    have h1 := congrArg (fun R => R (S x)) hST
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1
    rw [map_sub, h1, sub_self]
  rw [hker] at hmem
  exact sub_eq_zero.mp hmem

/-- **Direct finiteness of `L(Γ)`.** For `a, b ∈ L(Γ)`, `a * b = 1 → b * a = 1`. -/
theorem groupVonNeumann_direct_finite
    {a b : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (ha : a ∈ groupVonNeumann Γ) (hab : a * b = 1) :
    b * a = 1 := by
  have hcomp : liftOne a ∘L liftOne b = 1 := by
    ext x i g
    fin_cases i
    have h := congrArg (fun R => R (x 0) g) hab
    simpa [liftOne, mul_apply_eq_comp] using h
  have hrev := isGammaEquiv_direct_finite (liftOne_isGammaEquiv ha) hcomp
  ext f g
  have h := congrArg (fun R => R (coordIncl 1 0 f) 0 g) hrev
  simpa [liftOne, mul_apply_eq_comp] using h

/-- **Kaplansky's direct finiteness theorem for `ℂ[Γ]`.** For every discrete group `Γ` and
elements `a, b : MonoidAlgebra ℂ Γ`, `a * b = 1 → b * a = 1`. -/
theorem groupRing_direct_finite {a b : MonoidAlgebra ℂ Γ} (hab : a * b = 1) :
    b * a = 1 := by
  let leftRep : MonoidAlgebra ℂ Γ →ₐ[ℂ]
      (lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) :=
    MonoidAlgebra.lift ℂ _ Γ
      { toFun := leftTranslation
        map_one' := leftTranslation_one
        map_mul' := leftTranslation_mul }
  have hmem : ∀ x : MonoidAlgebra ℂ Γ, leftRep x ∈ groupVonNeumann Γ := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem (groupVonNeumann Γ)
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | single g c =>
      rw [show leftRep (MonoidAlgebra.single g c) = c • leftTranslation g by
        simp [leftRep]]
      exact (groupVonNeumann Γ).toStarSubalgebra.smul_mem
        ((mem_groupVonNeumann_iff Γ _).mpr fun h =>
          (leftTranslation_commute_rightTranslation g h).symm) c
  have heval : ∀ (x : MonoidAlgebra ℂ Γ) (g : Γ), leftRep x (pointMass 1) g = x.coeff g := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => intro g; simp
    | add u v hu hv =>
      intro g
      rw [map_add]
      change (leftRep u (pointMass 1) + leftRep v (pointMass 1)) g = (u + v).coeff g
      rw [lp.coeFn_add, Pi.add_apply, hu g, hv g]
      simp
    | single h c =>
      intro g
      classical
      rw [show leftRep (MonoidAlgebra.single h c) = c • leftTranslation h by
        simp [leftRep]]
      change c • leftTranslation h (pointMass 1) g = (MonoidAlgebra.single h c).coeff g
      rw [leftTranslation_pointMass, mul_one, pointMass_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hgh : h = g
      · subst hgh; simp
      · simp [hgh, Ne.symm hgh]
  have hrep_ab : leftRep a * leftRep b = 1 := by
    rw [← map_mul, hab, map_one]
  have hrep_ba : leftRep b * leftRep a = 1 :=
    groupVonNeumann_direct_finite (hmem a) hrep_ab
  apply MonoidAlgebra.coeff_injective
  ext g
  have h1 := heval (b * a) g
  have h2 := heval 1 g
  rw [map_mul, hrep_ba] at h1
  rw [map_one] at h2
  rw [← h1, h2]

end TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants
