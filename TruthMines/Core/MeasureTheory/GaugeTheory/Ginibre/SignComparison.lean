module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Ginibre comparison for finite sign-valued character interactions

For arbitrary multi-spin interactions represented by sign-valued characters
of a finite group, compare a model with inhomogeneous, possibly frustrated
couplings to a ferromagnetic model with pointwise dominating couplings.
The same twist of the two sets of couplings reduces the comparison to
two replicas and the cardinalities of character-equation fibers.

This is the finite comparison used in the physical center-vortex inequality.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre

open scoped BigOperators

/-- A Boolean twist denotes the negative sign precisely when it is true. -/
def sign (t : Bool) : ℝ := if t then -1 else 1

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

/-- Pointwise sign reversal of a family of real couplings. -/
def twist {P : Type*} (t : P → Bool) (J : P → ℝ) : P → ℝ :=
  fun p => sign (t p) * J p

@[simp] theorem twist_false {P : Type*} (J : P → ℝ) :
    twist (fun _ => false) J = J := by
  funext p
  simp [twist]

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num

variable {G P : Type*} [Group G] [Fintype G] [Fintype P] (χ : P → G →* ℝ)

/-- The genuine finite partition function for sign-valued character interactions.
Counting Haar rather than probability Haar is used; their ratios coincide. -/
noncomputable def partition (J : P → ℝ) : ℝ :=
  ∑ g : G, Real.exp (∑ p : P, J p * χ p g)

theorem partition_pos (J : P → ℝ) : 0 < partition χ J := by
  classical
  unfold partition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨1,Finset.mem_univ _⟩

private noncomputable def fiber (t : P → Bool) (A : Finset P) : Finset G := by
  classical exact Finset.univ.filter fun g => ∀ p ∈ A, χ p g = sign (t p)

private theorem card_fiber_le (t : P → Bool) (A : Finset P) :
    (fiber χ t A).card ≤ (fiber χ (fun _ => false) A).card := by
  classical
  by_cases h : ∃ x, x ∈ fiber χ t A
  · obtain ⟨x,hx⟩ := h
    apply Finset.card_le_card_of_injOn (f := fun g : G => x⁻¹*g)
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro p hp
      have ex := (Finset.mem_filter.mp hx).2 p hp
      have eg := (Finset.mem_filter.mp hg).2 p hp
      have ee : χ p x * χ p (x⁻¹*g) = χ p g := by rw [← map_mul]; simp
      rw [ex,eg] at ee
      cases ht : t p <;> simp [ht] at ee ⊢ <;> linarith
    · intro g _ g' _ he
      exact mul_left_cancel he
  · have he : fiber χ t A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨x,hx⟩
    simp [he]

omit [Fintype G] [Fintype P] in
private theorem exp_character (hχ : ∀ p g, χ p g = 1 ∨ χ p g = -1)
    (t : P → Bool) (K : P → ℝ) (p : P) (g : G) :
    Real.exp (twist t K p * χ p g) =
      Real.exp (-K p) * (1 + if χ p g = sign (t p) then Real.exp (2*K p)-1 else 0) := by
  have he : Real.exp (-K p) * Real.exp (2*K p) = Real.exp (K p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rcases hχ p g with hp|hp
  · cases ht : t p
    · simpa [twist,ht,hp] using he.symm
    · norm_num [twist,ht,hp]
  · cases ht : t p
    · norm_num [twist,ht,hp]
    · simpa [twist,ht,hp] using he.symm

private theorem partition_expansion (hχ : ∀ p g, χ p g = 1 ∨ χ p g = -1)
    (t : P → Bool) (K : P → ℝ) :
    partition χ (twist t K) = (∏ p : P, Real.exp (-K p)) *
      ∑ A : Finset P, ((fiber χ t A).card : ℝ) * ∏ p ∈ A, (Real.exp (2*K p)-1) := by
  classical
  unfold partition
  simp_rw [Real.exp_sum, exp_character χ hχ t K, Finset.prod_mul_distrib,
    Finset.prod_one_add, Finset.powerset_univ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  simp_rw [Finset.prod_ite_zero]
  calc
    _ = ∑ g ∈ fiber χ t A, ∏ i ∈ A, (Real.exp (2 * K i)-1) := by
      unfold fiber
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : ∀ i ∈ A, χ i g = sign (t i) <;> simp [h]
    _ = _ := by simp [nsmul_eq_mul]

/-- Reversing any subset of nonnegative character couplings cannot increase
the partition function. No assumption on independence of the characters is
made: every nonempty affine fiber has the size of the homogeneous fiber. -/
theorem partition_twist_le (hχ : ∀ p g, χ p g = 1 ∨ χ p g = -1)
    (K : P → ℝ) (hK : ∀ p, 0 ≤ K p) (t : P → Bool) :
    partition χ (twist t K) ≤ partition χ K := by
  have he := twist_false K
  conv_rhs => rw [← he]
  rw [partition_expansion χ hχ t, partition_expansion χ hχ (fun _ => false)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  apply Finset.sum_le_sum
  intro A _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le χ t A)
    (Finset.prod_nonneg fun p _ => sub_nonneg.mpr (Real.one_le_exp (by linarith [hK p])))

/-- On two replicas, change the first group variable to its product with the
second. This is an exact finite Haar change of variables. -/
private theorem partition_mul (I J : P → ℝ) :
    partition χ I * partition χ J =
      ∑ g : G, partition χ (fun p => I p * χ p g + J p) := by
  classical
  unfold partition
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Equiv.sum_comp (Equiv.mulRight y)
    (fun x : G => Real.exp (∑ p : P, I p * χ p x) * Real.exp (∑ p : P, J p * χ p y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  change I p * χ p (x*y) + J p * χ p y = _
  rw [map_mul]
  ring

/-- Ginibre's two-replica comparison of signed interactions.
For arbitrary real couplings J and nonnegative dominating couplings K,
reversing the same interactions costs no more relative partition weight
in the first model than in the ferromagnetic comparison model. -/
theorem partition_ginibre (hχ : ∀ p g, χ p g = 1 ∨ χ p g = -1)
    (J K : P → ℝ) (hJK : ∀ p, |J p| ≤ K p) (t : P → Bool) :
    partition χ J * partition χ (twist t K) ≤ partition χ (twist t J) * partition χ K := by
  rw [partition_mul, partition_mul]
  apply Finset.sum_le_sum
  intro g _
  let C (p : P) := twist t J p * χ p g + K p
  have he : (fun p => J p * χ p g + twist t K p) = twist t C := by
    funext p
    dsimp [C,twist]
    cases t p <;> simp [add_comm]
  rw [he]
  apply partition_twist_le χ hχ C
  intro p
  have h := abs_le.mp (hJK p)
  rcases hχ p g with hg|hg <;> cases ht : t p <;>
    simp [C,twist,hg,ht] <;> linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre
