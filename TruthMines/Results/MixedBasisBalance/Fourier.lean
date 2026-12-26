module

public import TruthMines.Results.MixedBasisBalance.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.FieldSimp

/-!
# Weighted counts of relations

The coefficient at z of the product of `1 + u χᵢ` is the generating function of
subsets summing to z. Parseval bounds all of these counts at once, even though
the indexed characters need only be independent within each of the k bases.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset Real
open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] {k n : ℕ}

def sgn (a : F) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] theorem abs_sgn (a : F) : |sgn a| = 1 := by unfold sgn; split <;> simp
theorem sgn_add (a b : F) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> simp [sgn, twice_eq_zero]

def χ (z : Dual n) (x : Cube n) : ℝ := sgn (z x)

@[simp] theorem abs_char (z : Dual n) (x : Cube n) : |χ z x| = 1 := abs_sgn _

omit [Fintype I] in
theorem char_prod (v : I → Dual n) (s : Finset I) (x : Cube n) :
    ∏ i ∈ s, χ (v i) x = χ (∑ i ∈ s, v i) x := by
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    simp [χ, sgn_add]

theorem char_expect (z : Dual n) : (𝔼 x, χ z x) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · simp [hz, χ]
  have hx : ∃ a, z a ≠ 0 := by
    by_contra! h
    exact hz (LinearMap.ext h)
  obtain ⟨a,ha⟩ := hx
  have he := Fintype.expect_equiv (Equiv.addRight a)
    (fun x => χ z x * (-1)) (χ z) (by intro x; simp [χ, sgn_add, show sgn (z a) = -1 from by simp [sgn, ha]])
  rw [← expect_mul] at he
  rw [ite_eq_right hz]
  linarith

theorem char_orthogonal (z w : Dual n) :
    (𝔼 x, χ z x * χ w x) = if z = w then 1 else 0 := by
  have hw : z + w = 0 ↔ z = w := by
    rw [← neg_eq_iff_add_eq_zero, neg_eq_iff_add_eq_zero.mpr (twice_eq_zero z)]
  simpa only [hw, χ, LinearMap.add_apply, sgn_add] using char_expect (z + w)

/-- Exponential moment of a signed sum of the coordinates of a single frame. -/
theorem frame_mgf (L : Cube n ≃ₗ[F] Cube n) (b : Cube n) (a : ℝ) :
    (𝔼 x, exp (a * ∑ j, sgn (L x j + b j))) ≤ exp (n * (a ^ 2 / 2)) := by
  calc
    _ = 𝔼 x : Cube n, ∏ j, exp (a * sgn (x j)) := by
      apply Fintype.expect_equiv (L.toEquiv.trans (Equiv.addRight b))
      intro x
      rw [mul_sum, Real.exp_sum]; rfl
    _ = cosh a ^ n := by
      refine (expect_pi_prod (fun (_ : Fin n) (u : F) => exp (a * sgn u))).trans ?_
      have h : (𝔼 u : F, exp (a * sgn u)) = cosh a := by
        have hU : (univ : Finset F) = {0, 1} := by decide
        rw [expect_eq_sum_div_card, hU]
        simp [sgn, Real.cosh_eq]
      simp [h]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.cosh_pos a).le (Real.cosh_le_exp_half_sq a) _

/-- Subsets are of coordinate indices, including all occurrences of repeated maps. -/
def reps (v : I → V) (z : V) : Finset (Finset I) :=
  univ.filter (fun s => ∑ i ∈ s, v i = z)

@[simp] theorem mem_reps {v : I → V} {z : V} {s : Finset I} :
    s ∈ reps v z ↔ ∑ i ∈ s, v i = z := by simp [reps]

def mass (v : I → V) (u : ℝ) (z : V) : ℝ :=
  ∑ s ∈ reps v z, u ^ s.card

theorem mass_nn (v : I → V) {u : ℝ} (hu : 0 ≤ u) (z : V) : 0 ≤ mass v u z :=
  sum_nonneg fun _ _ => by positivity

private theorem product_eq (v : I → Dual n) (u : ℝ) (x : Cube n) :
    (∏ i, (u * χ (v i) x + 1)) = ∑ z, mass v u z * χ z x := by
  rw [prod_add_one, powerset_univ]
  rw [← sum_fiberwise univ (fun s : Finset I => ∑ i ∈ s, v i)]
  refine sum_congr rfl fun z _ => ?_
  unfold mass reps
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_mul_distrib, prod_const, char_prod, (mem_filter.mp hs).2]

theorem mass_sq (v : I → Dual n) (u : ℝ) :
    ∑ z, (mass v u z)^2 = 𝔼 x, (∏ i, (u * χ (v i) x + 1))^2 := by
  let f (z : Dual n) := mass v u z
  have h (z : Dual n) : (𝔼 x, χ z x * ∑ w, f w * χ w x) = f z := by
    simp_rw [mul_sum, mul_left_comm (χ z _) (f _) _, expect_sum_comm, ← mul_expect,
      char_orthogonal]
    simp
  simp_rw [product_eq]
  change ∑ z, f z ^ 2 = 𝔼 x, (∑ z, f z * χ z x)^2
  conv_rhs =>
    enter [2, x]
    rw [sq, sum_mul]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [mul_assoc, ← mul_expect, h, sq]

/-- At scale u the second moment costs at most k times an exponential in nk²u². -/
theorem coords_mass_sq (hk : 0 < k) (L : Frames k n) (u : ℝ) (hu : |u| ≤ 1) :
    ∑ z, (mass (coords L) u z)^2 ≤
      k * exp (n * ((k * (2*u))^2 / 2)) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let f (i : Fin k) (x : Cube n) := 2*u * ∑ j, sgn (L i x j)
  rw [mass_sq]
  calc
    _ ≤ 𝔼 x, ∑ i, exp (k * f i x) := by
      apply expect_le_expect
      intro x _
      obtain ⟨i,hi,him⟩ := exists_max_image univ (fun i => f i x) univ_nonempty
      calc
        _ ≤ (∏ p, exp (u * χ (coords L p) x))^2 := by
          apply pow_le_pow_left₀
          · apply prod_nonneg
            intro p _
            have h : |u * χ (coords L p) x| ≤ 1 := by simpa [abs_mul]
            linarith [(abs_le.mp h).1]
          · refine Finset.prod_le_prod₀ ?_ (fun _ _ => Real.add_one_le_exp _)
            intro p _
            have h : |u * χ (coords L p) x| ≤ 1 := by simpa [abs_mul]
            linarith [(abs_le.mp h).1]
        _ = exp (∑ j, f j x) := by
          rw [← Real.exp_sum, ← Real.exp_nat_mul, Fintype.sum_prod_type, ← mul_sum]
          congr 1
          simp [χ, ← mul_sum, mul_assoc]
        _ ≤ exp (k * f i x) := by
          apply Real.exp_le_exp.mpr
          simpa using sum_le_card_nsmul univ (fun j => f j x) (f i x) him
        _ ≤ _ := single_le_sum (fun j _ => (Real.exp_pos (k * f j x)).le) hi
    _ ≤ _ := by
      rw [expect_sum_comm]
      have hle (i : Fin k) (_ : i ∈ univ) :
          (𝔼 x, exp (k * f i x)) ≤ exp (n * ((k * (2*u))^2 / 2)) := by
        simpa [f,mul_assoc] using frame_mgf (L i) 0 (k * (2*u))
      simpa using sum_le_sum hle

end TruthMines.Results.MixedBasisBalance
