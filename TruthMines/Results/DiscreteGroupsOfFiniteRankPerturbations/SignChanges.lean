module

public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Basic
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.ContainsC0

/-!
# Sign changes on a copy of `c₀`

If a Banach space contains a subspace isomorphic to `c₀`, then it has an infinite bounded group of
finite-rank perturbations of the identity that is discrete in the strong operator topology. The
group consists of the finite sign changes of the coordinates in a subspace isomorphic to the space
`c` of convergent sequences, extended to the whole space by the Hahn–Banach theorem. A vector whose
coordinates are all equal to `1` distinguishes its elements.

Antunes, Ferenczi, Grivaux and Rosendal showed that the sign changes on `c` with eventually constant
signs form a discrete group. The group used here corresponds to its subgroup of index two in which
the signs are eventually `+1`. The other sign changes, for example `-1`, are not finite-rank
perturbations of the identity.
-/

@[expose] public section

open Module Set
open scoped symmDiff

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The operator `x ↦ ∑ n ∈ A, φ n x • v n`. If the functionals `φ n` are biorthogonal to the
vectors `v n`, then it is the projection onto the span of the vectors `v n` with `n ∈ A`, along the
common kernel of the functionals `φ n` with `n ∈ A`. -/
def coordProj (φ : ℕ → StrongDual 𝕜 X) (v : ℕ → X) (A : Finset ℕ) : X →L[𝕜] X :=
  ∑ n ∈ A, (φ n).smulRight (v n)

theorem coordProj_apply (φ : ℕ → StrongDual 𝕜 X) (v : ℕ → X) (A : Finset ℕ) (x : X) :
    coordProj φ v A x = ∑ n ∈ A, φ n x • v n := by
  simp [coordProj]

section Biorthogonal

variable {φ : ℕ → StrongDual 𝕜 X} {v : ℕ → X} (hφ : ∀ m n, φ m (v n) = if m = n then 1 else 0)

include hφ

theorem apply_coordProj (A : Finset ℕ) (n : ℕ) (x : X) :
    φ n (coordProj φ v A x) = if n ∈ A then φ n x else 0 := by
  rw [coordProj_apply, map_sum]
  simp only [map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq A n fun m => φ m x

theorem coordProj_coordProj (A B : Finset ℕ) (x : X) :
    coordProj φ v A (coordProj φ v B x) = coordProj φ v (A ∩ B) x := by
  rw [coordProj_apply φ v A, coordProj_apply φ v (A ∩ B), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [apply_coordProj hφ]
  split_ifs <;> simp

/-- Two sign changes compose to the sign change for the symmetric difference. -/
theorem signChange_signChange (A B : Finset ℕ) (x : X) :
    (x - (2 : 𝕜) • coordProj φ v B x) -
        (2 : 𝕜) • coordProj φ v A (x - (2 : 𝕜) • coordProj φ v B x) =
      x - (2 : 𝕜) • coordProj φ v (A ∆ B) x := by
  have h1 : coordProj φ v (A ∆ B) x + (2 : 𝕜) • coordProj φ v (A ∩ B) x =
      coordProj φ v A x + coordProj φ v B x := by
    simp only [coordProj_apply]
    have h2 := Finset.sum_union (f := fun n => φ n x • v n) (disjoint_symmDiff_inf A B)
    have h3 : A ∆ B ∪ A ⊓ B = A ∪ B := symmDiff_sup_inf A B
    have h4 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n => φ n x • v n)
    rw [h3] at h2
    rw [← h4, h2, two_smul, add_assoc]
    rfl
  rw [map_sub, map_smul, coordProj_coordProj hφ]
  have h2 : coordProj φ v (A ∆ B) x =
      coordProj φ v A x + coordProj φ v B x - (2 : 𝕜) • coordProj φ v (A ∩ B) x :=
    eq_sub_of_add_eq h1
  rw [h2]
  simp only [smul_sub, smul_add]
  abel

/-- The sign change of the coordinates in `A`, as an automorphism. -/
noncomputable def signChange (A : Finset ℕ) : X ≃L[𝕜] X :=
  have h : ∀ x, (1 - (2 : 𝕜) • coordProj φ v A : X →L[𝕜] X)
      ((1 - (2 : 𝕜) • coordProj φ v A : X →L[𝕜] X) x) = x := fun x => by
    have h1 := signChange_signChange hφ A A x
    rw [symmDiff_self] at h1
    refine h1.trans ?_
    simp [coordProj_apply]
  ContinuousLinearEquiv.equivOfInverse (1 - (2 : 𝕜) • coordProj φ v A)
    (1 - (2 : 𝕜) • coordProj φ v A) h h

theorem signChange_apply (A : Finset ℕ) (x : X) :
    signChange hφ A x = x - (2 : 𝕜) • coordProj φ v A x := rfl

theorem signChange_empty : signChange hφ ∅ = 1 := by
  ext x
  rw [signChange_apply, coordProj_apply, Finset.sum_empty, smul_zero, sub_zero]
  rfl

/-- The group of finite sign changes. -/
def signChangeGroup : Subgroup (X ≃L[𝕜] X) where
  carrier := range (signChange hφ)
  one_mem' := ⟨∅, signChange_empty hφ⟩
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ∆ B, by ext x; exact (signChange_signChange hφ A B x).symm⟩
  inv_mem' := by
    rintro _ ⟨A, rfl⟩
    exact ⟨A, by ext x; rfl⟩

theorem isFiniteRankPerturbation_signChange (A : Finset ℕ) :
    IsFiniteRankPerturbation (signChange hφ A) := by
  classical
  have h1 : FiniteDimensional 𝕜 (Submodule.span 𝕜 ((A.image v : Finset X) : Set X)) :=
    FiniteDimensional.span_finset 𝕜 _
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span 𝕜 (A.image v : Finset X)) ?_
  rintro _ ⟨x, rfl⟩
  have h2 : signChange hφ A x - x = -((2 : 𝕜) • coordProj φ v A x) := by
    rw [signChange_apply]
    abel
  change signChange hφ A x - x ∈ _
  rw [h2, coordProj_apply]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n hn => ?_))
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using ⟨n, hn, rfl⟩))

theorem signChange_injective : Function.Injective fun n => signChange hφ {n} := by
  intro n m hnm
  by_contra hne
  have h1 := congrArg (fun g : X ≃L[𝕜] X => φ n (g (v n))) hnm
  simp only [signChange_apply, map_sub, map_smul, apply_coordProj hφ, hφ,
    Finset.mem_singleton, ite_true, ite_eq_right hne, smul_eq_mul, mul_one, mul_zero,
    sub_zero] at h1
  norm_num at h1

end Biorthogonal

/-- A Banach space containing `c₀` has an infinite bounded group of finite-rank perturbations of the
identity that is discrete in the strong operator topology. -/
theorem ContainsC0.exists_infinite_isSOTDiscrete (h : ContainsC0 𝕜 X) :
    ∃ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G ∧ (∀ g ∈ G, IsFiniteRankPerturbation g) ∧
      IsSOTDiscrete G ∧ (G : Set (X ≃L[𝕜] X)).Infinite := by
  obtain ⟨w, f, K, hfw, hfK, hsum⟩ := h.exists_biorthogonal
  have hK : 0 ≤ K := (norm_nonneg _).trans (hfK 0)
  let φ : ℕ → StrongDual 𝕜 X := fun n => f (n + 1) + f 0
  let v : ℕ → X := fun n => w (n + 1)
  have hφ : ∀ m n, φ m (v n) = if m = n then 1 else 0 := fun m n => by
    simp [φ, v, hfw]
  have hφ0 : ∀ m, φ m (w 0) = 1 := fun m => by simp [φ, hfw]
  have hφK : ∀ n, ‖φ n‖ ≤ 2 * K := fun n => by
    refine (norm_add_le _ _).trans ?_
    have h1 := hfK (n + 1)
    have h2 := hfK 0
    linarith
  have hv : ∀ (A : Finset ℕ) x, ‖coordProj φ v A x‖ ≤ K * (2 * K * ‖x‖) := fun A x => by
    have h1 := hsum (A.map ⟨Nat.succ, Nat.succ_injective⟩) (fun n => φ (n - 1) x) (2 * K * ‖x‖)
      (by positivity) fun n _ => ContinuousLinearMap.le_of_opNorm_le _ (hφK _) x
    rw [Finset.sum_map] at h1
    rw [coordProj_apply]
    exact h1
  have hb : IsBoundedGroup (signChangeGroup hφ) := by
    refine ⟨1 + 2 * (K * (2 * K)), ?_⟩
    rintro _ ⟨A, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    change ‖x - (2 : 𝕜) • coordProj φ v A x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, RCLike.norm_ofNat]
    have := hv A x
    linarith
  refine ⟨signChangeGroup hφ, hb, ?_, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    exact isFiniteRankPerturbation_signChange hφ A
  · refine hb.isSOTDiscrete (I := {w 0}) (ε := 1 / (K + 1)) (by positivity) ?_
    rintro _ ⟨A, rfl⟩ hA
    have h1 := hA (w 0) (Finset.mem_singleton_self _)
    rcases A.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
    · exact signChange_empty hφ
    · exfalso
      have h2 : φ n (signChange hφ A (w 0) - w 0) = -2 := by
        rw [signChange_apply, sub_sub_cancel_left, map_neg, map_smul, apply_coordProj hφ,
          ite_eq_left hn, hφ0, smul_eq_mul, mul_one]
      have h3 := ContinuousLinearMap.le_of_opNorm_le _ (hφK n) (signChange hφ A (w 0) - w 0)
      rw [h2, norm_neg, RCLike.norm_ofNat] at h3
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [norm_nonneg (signChange hφ A (w 0) - w 0)]
  · exact infinite_of_injective_forall_mem (signChange_injective hφ) fun n => ⟨{n}, rfl⟩

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
