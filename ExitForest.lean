module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-!
# Summing additional unspecified excursions

After healing, an event is encoded by a remaining configuration
and a list of bounded words, one at each required root. The alphabet
may include the ordered spanning tree code and the choices of neighbors.
The original weights need only satisfy a one-sided comparison.
-/

@[expose] public section
namespace ExitForest
noncomputable section

abbrev Code (D N : ℕ) := Σ n : Fin (N+1), (Fin n.val → Fin D)

def cost {D N : ℕ} (p : ℝ) (c : Code D N) := p^(c.1.val+1)

theorem one (D N : ℕ) {p : ℝ} (hp : 0 ≤ p) (h : D*p < 1) :
    (∑ c : Code D N, cost p c) ≤ p / (1-D*p) := by
  have he : (∑ c : Code D N, cost p c) =
      p * ∑ j ∈ Finset.range (N+1), (D*p)^j := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [cost, pow_succ, mul_pow]
    ring
  rw [he, le_div_iff₀ (by linarith : 0 < 1-(D:ℝ)*p)]
  have ht := geom_sum_mul ((D:ℝ)*p) (N+1)
  have hn : 0 ≤ p * (D*p)^(N+1) := by positivity
  linarith only [congrArg (fun t => p*t) ht, hn]

variable {J Ω A : Type*} [Fintype J] [Fintype Ω] [Fintype A]

theorem weighted {D N : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (h : D*p < 1)
    (costRoot : J → ℝ) (hc : ∀ j, 0 ≤ costRoot j)
    (Z : Ω → ℝ) (hz : ∀ ω, 0 ≤ Z ω) (W : A → ℝ)
    (keep : A → Ω) (code : A → J → Code D N)
    (inj : Function.Injective (fun a => (keep a,code a)))
    (pay : ∀ a, W a ≤ Z (keep a) * ∏ j, (costRoot j * cost p (code a j))) :
    ∑ a, W a ≤ (∑ ω, Z ω) * ∏ j, (costRoot j * (p/(1-D*p))) := by
  classical
  let L := fun x : Ω × (J → Code D N) =>
    Z x.1 * ∏ j, (costRoot j * cost p (x.2 j))
  have hn : ∀ x, 0 ≤ L x := by
    intro x
    exact mul_nonneg (hz _) (Finset.prod_nonneg fun i _ => mul_nonneg (hc i) (pow_nonneg hp _))
  calc
    _ ≤ ∑ a, L (keep a, code a) := Finset.sum_le_sum fun a _ => pay a
    _ = ∑ t ∈ Finset.univ.image (fun a => (keep a, code a)), L t :=
      (Finset.sum_image (Set.injOn_of_injective inj)).symm
    _ ≤ ∑ t, L t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hn i
    _ = (∑ ω, Z ω) * ∏ j, ∑ c : Code D N, (costRoot j * cost p c) := by
      rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [L, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => hz i)
      apply Finset.prod_le_prod₀
      · exact fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (hc j) (pow_nonneg hp _)
      · intro j _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (one D N hp h) (hc j)

theorem required {D N : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (h : D*p < 1)
    (Z : Ω → ℝ) (hz : ∀ ω, 0 ≤ Z ω) (W : A → ℝ)
    (keep : A → Ω) (code : A → J → Code D N)
    (inj : Function.Injective (fun a => (keep a,code a)))
    (pay : ∀ a, W a ≤ Z (keep a) * ∏ j, cost p (code a j)) :
    ∑ a, W a ≤ (∑ ω, Z ω) * (p/(1-D*p))^Fintype.card J := by
  simpa [div_pow] using weighted hp h (fun _ : J => 1) (fun _ => zero_le_one) Z hz W keep code inj
    (by simpa using pay)

end
end ExitForest

