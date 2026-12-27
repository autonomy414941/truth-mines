module

public import TruthMines.Results.RingSpinMoments.RayTerms
import Mathlib.Tactic.Ring

/-! A necessary condition on the connection itself, in every complex null direction. -/
@[expose] public noncomputable section
open Matrix PowerSeries
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


/-- The curvature of the Cartesian connection t A divided by t, including
its quadratic part. The physical derivative is taken before division. -/
def curl (A : Potential) (i j : Axis) : MatFn :=
  (A j).map (act i) - (A i).map (act j) + t • (A i * A j - A j * A i)

lemma atPoint_apply (p : Point) (M : MatFn) (i j : Axis) :
    atPoint p M i j = value p (M i j) := rfl

lemma curl_zero (A : Potential) (i j : Axis) : atPoint 0 (curl A i j) = 0 := by
  apply Matrix.ext
  intro a b
  simp [atPoint_apply, curl, act, cart, t]

lemma Null.term_curl {n : Vec} (hn : Null n) (A : Potential) (i j : Axis) (k : ℕ) :
    term n (k+1) (curl A i j) =
      (-2*((k : ℂ)+1)) • (n i • term n k (A j) - n j • term n k (A i)) := by
  apply Matrix.ext
  intro a b
  simp only [term_apply, curl, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, hn.jet_t, zero_mul,
    add_zero, hn.jet_act, coeff_smul, coeff_step]
  ring

lemma Null.term_contract {n : Vec} (hn : Null n) (A : Potential) (i : Axis)
    (z : Vec) (hz : z ⬝ᵥ n = 0) (k : ℕ) :
    ∑ j, z j • term n (k+1) (curl A i j) =
      (-2*((k : ℂ)+1)*n i) • term n k (along A z) := by
  simp only [hn.term_curl, smul_sub, Finset.sum_sub_distrib, along, map_sum, map_smul,
    Finset.smul_sum]
  have e : ∑ j, z j • ((-2*((k : ℂ)+1)) • (n j • term n k (A i))) = 0 := by
    simp_rw [← mul_smul, mul_left_comm (z _) (-2*((k : ℂ)+1))]
    rw [← Finset.sum_smul, ← Finset.mul_sum, show ∑ j, z j * n j = 0 from hz,
      mul_zero, zero_smul]
  rw [e, sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_smul]
  ring_nf

/-- The necessary integrability conditions of a parallel line, before
complexifying the ray direction. -/
def RadialHolonomy (A : Potential) (v : Vec) : Prop :=
  ∀ i j, ∀ x : Point, RayTest A (vector x) v (curl A i j)

lemma RadialHolonomy.recursion {A : Potential} {v n : Vec} (h : RadialHolonomy A v)
    (hn : Null n) (hi : n ≠ 0) (z : Vec) (hz : z ⬝ᵥ n = 0) (k : ℕ)
    (hA : ∀ l < k, term n l (along A n) ∈ stab v) : term n k (along A z) ∈ stab v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hi
  change n i ≠ 0 at hi
  have hw : ∑ j, z j • term n (k+1) (curl A i j) ∈ stab v := by
    refine (stab v).sum_mem fun j _ => (stab v).smul_mem ?_ _
    apply (ray_complex (h i j) n).one_more (curl_zero A i j) hA
  rw [hn.term_contract A i z hz] at hw
  have hk : (k : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact stab_of_smul (mul_ne_zero (mul_ne_zero (by simp) hk) hi) hw

lemma RadialHolonomy.screen {A : Potential} {v n : Vec} (h : RadialHolonomy A v)
    (hn : Null n) (hi : n ≠ 0) {z : Vec} (hz : z ⬝ᵥ n = 0) (k : ℕ) :
    term n k (along A z) ∈ stab v := by
  have hnn : n ⬝ᵥ n = 0 := by
    simpa only [dotProduct,pow_two,Null] using hn
  have ha (l : ℕ) : term n l (along A n) ∈ stab v := by
    induction l using Nat.strong_induction_on with
    | h l ih => exact h.recursion hn hi n hnn l ih
  exact h.recursion hn hi z hz k (fun l _ => ha l)

end Kelvin

end TruthMines.Results.RingSpinMoments
