module

public import TruthMines.Results.DigitIndependence.Operator

/-!
# Two equations for every monomial translate

If A kills an algebraic series f, applying A to a monomial multiple
of f gives a series in the span of the same monomial times finitely
many fixed algebraic series. Shifting back, one second operator B
therefore suffices for every choice of monomial.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence.Series

open HahnSeries
open scoped Classical

variable {K : Type} [Field K] [Algebra ℝ K]

private theorem iter_right (i : ℕ) (x : K⟦ℝ⟧) :
    iter (i+1) x = iter i (euler x) := by
  rw [iter, pow_succ]
  rfl

theorem euler_single (r : ℝ) (c : K) :
    euler (single r c) = (algebraMap ℝ K r) • single r c := by
  ext t
  rw [coeff_euler,coeff_smul,coeff_single,smul_eq_mul]
  split <;> simp_all

private theorem translated (φ : K⟦ℝ⟧ →ₗ[K] K⟦ℝ⟧) (r : ℝ) (c : K) (f : K⟦ℝ⟧) (n : ℕ)
    (h : ∀ i ≤ n, φ (single r c * iter i f) = 0) :
    φ (iter n (single r c * f)) = 0 := by
  induction n generalizing f with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [iter_right, euler_mul, euler_single, smul_mul_assoc, map_add, map_smul,
      map_add, map_smul, ih f (fun i hi => h i (by omega)), smul_zero, zero_add]
    exact ih _ fun i hi => by rw [← iter_right, h (i+1) (by omega)]

def Op.pair (A B : Op K) (r : ℝ) : K⟦ℝ⟧ →ₗ[K] K⟦ℝ⟧ :=
  B.act.comp ((LinearMap.mulLeft K (single (-r) (1:K))).comp A.act)

private theorem pair_zero (A B : Op K) (f : K⟦ℝ⟧)
    (ha : A.act f = 0)
    (hb : ∀ i j : Fin A.n, B.act (A.p i * iter j.val f) = 0) (r : ℝ) (c : K) :
    A.pair B r ((1 - single r c)*f) = 0 := by
  simp only [Op.pair, LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul, one_mul, map_sub,
    ha, map_zero, zero_sub, neg_eq_zero]
  rw [A.apply, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  let φ := B.act.comp ((LinearMap.mulLeft K (single (-r) (1:K))).comp (LinearMap.mulLeft K (A.p i)))
  apply translated φ
  intro j hj
  let k : Fin A.n := ⟨j,lt_of_le_of_lt hj i.isLt⟩
  have he : single (-r) (1:K) * single r c = algebraMap K K⟦ℝ⟧ c := by
    rw [single_mul_single, neg_add_cancel, one_mul, HahnSeries.algebraMap_apply,
      C_apply]
    rfl
  change B.act (single (-r) (1:K) * (A.p i * (single r c * iter k.val f))) = 0
  rw [mul_left_comm _ (A.p i), ← mul_assoc (single (-r) (1:K)), he, ← Algebra.smul_def,
    mul_smul_comm, map_smul, hb, smul_zero]

variable [CharZero K]

theorem two_equations {f : K⟦ℝ⟧} (hf : IsAlgebraic (base K) f) :
    ∃ A B : Op K, ∀ (r : ℝ) (c : K), A.pair B r ((1-single r c)*f) = 0 := by
  let L := IntermediateField.adjoin (base K) ({f} : Set K⟦ℝ⟧)
  have : FiniteDimensional (base K) L := IntermediateField.adjoin.finiteDimensional hf.isIntegral
  have h : f ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨A,ha⟩ := annihilator L (fun _ : Unit => f) (fun _ => h)
  let v (i : Fin A.n × Fin A.n) := A.p i.1 * iter i.2.val f
  have hv (i : Fin A.n × Fin A.n) : v i ∈ L := by
    have hu : A.p i.1 ∈ base K := in_fractions (R := finiteSums K) (A.finite i.1)
    exact L.mul_mem (L.algebraMap_mem ⟨_,hu⟩) (iter_mem L h _)
  obtain ⟨B,hb⟩ := annihilator L v hv
  exact ⟨A,B, pair_zero A B f (ha ()) fun i j => hb (i,j)⟩

end TruthMines.DigitIndependence.Series
