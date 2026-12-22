module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spacelike frames and timelike orthogonal complements

A spacelike subspace of codimension one forces positivity on the complement
of every timelike vector. Unlike the existing observer-frame theorem, no
pre-existing Lorentzian metric or index-one witness is assumed. There is no
global time orientation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Core.Geometry.Lorentzian.Inertia
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- In a finite-dimensional real symmetric form admitting a positive subspace of
codimension one, the orthogonal complement of every negative vector is positive definite. -/
theorem positive_on_timelike_orthogonal (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (S : W →ₗ[ℝ] V) (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1)
    (hS : ∀ w : W, w ≠ 0 → 0 < B (S w) (S w))
    {t : V} (ht : B t t < 0) (v : V) (hort : B t v = 0) (hv : v ≠ 0) : 0 < B v v := by
  let A : (W × ℝ) →ₗ[ℝ] V := S.coprod (LinearMap.toSpanSingleton ℝ V t)
  have An (w : W) (a : ℝ) : A (w,a) = S w + a • t := rfl
  have hpos (w : W) : 0 ≤ B (S w) (S w) := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hS w hw).le
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    rintro ⟨w,a⟩ h
    rw [An] at h
    have hs : S w = -(a • t) := by
      simpa using congrArg (fun z : V => z - a • t) h
    have q : B (S w) (S w) = a ^ 2 * B t t := by
      rw [hs]
      simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have ha : a = 0 := by
      by_contra ha
      exact (not_lt_of_ge (hpos w)) (q.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) ht))
    have hw : w = 0 := by
      by_contra hw
      have hp := hS w hw
      rw [q, ha] at hp
      simp at hp
    simp [hw,ha]
  have hd : Module.finrank ℝ (W × ℝ) = Module.finrank ℝ V := by simp [Module.finrank_prod,hdim]
  obtain ⟨⟨w,a⟩, hwa⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj v
  rw [An] at hwa
  subst v
  by_cases ha : a = 0
  · have hw : w ≠ 0 := by
      intro hw
      apply hv
      simp [ha,hw]
    simpa [ha] using hS w hw
  · have q : B (S w + a • t) (S w + a • t) = B (S w) (S w) - a ^ 2 * B t t := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq (S w) t]
      simp only [map_add, map_smul, smul_eq_mul] at hort
      linear_combination 2 * a * hort
    rw [q]
    linarith [hpos w, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) ht]

/-- The codimension-one frame criterion yields the normalized intrinsic timelike
witness used by the smooth metric interface. No timelike orientation is chosen globally. -/
theorem normalized_timelike_of_spacelike_frame (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (S : W →ₗ[ℝ] V) (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1)
    (hS : ∀ w : W, w ≠ 0 → 0 < B (S w) (S w))
    {t : V} (ht : B t t < 0) :
    ∃ n : V, B n n = -1 ∧ ∀ v : V, B n v = 0 → v ≠ 0 → 0 < B v v := by
  let s := Real.sqrt (-(B t t))
  have hs : 0 < s := Real.sqrt_pos.2 (neg_pos.2 ht)
  have hsq : s ^ 2 = -(B t t) := Real.sq_sqrt (neg_nonneg.2 ht.le)
  refine ⟨s⁻¹ • t, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hs.ne']
    nlinarith [hsq]
  · intro v orth hv
    have orth' : B t v = 0 := by
      simpa [map_smul, hs.ne', smul_eq_mul] using orth
    exact positive_on_timelike_orthogonal B hB S hdim hS ht v orth' hv



end TruthMines.Core.Geometry.Lorentzian.Inertia
