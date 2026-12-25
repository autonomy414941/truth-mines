module

public import TruthMines.Results.AbcDensity.PrimeSum
public import TruthMines.Results.AbcDensity.Prescription

/-!
# An Euler product for the tilted radical weight

Insert the exponent vector of each positive integer into a finite
product of finite sums. In the following estimates even the bound
for this finite product will be independent of the integer cutoff.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {N n p : ℕ} {σ : ℝ}

def mass (σ : ℝ) (n : ℕ) := 1 / ((ABC.radical n:ℝ) * (n:ℝ)^σ)
def total (σ : ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, mass σ n

lemma mass_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ mass σ n := by unfold mass; positivity

lemma total_nonneg (σ : ℝ) (N : ℕ) : 0 ≤ total σ N :=
  sum_nonneg fun n _ => mass_nonneg σ n

private def term (σ : ℝ) (p j : ℕ) :=
  if j = 0 then (1:ℝ) else 1 / ((p:ℝ) * ((p:ℝ)^σ)^j)

private lemma term_nonneg (σ : ℝ) (p j : ℕ) : 0 ≤ term σ p j := by
  unfold term
  split <;> positivity

private lemma in_primes (hn : n ≤ N) : n.primeFactors ⊆ N.primesLE := fun _ h =>
  Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors h).trans hn,Nat.prime_of_mem_primeFactors h⟩

private lemma mass_eq (hn : n ∈ Icc 1 N) (σ : ℝ) :
    mass σ n = ∏ p ∈ N.primesLE, term σ p (n.factorization p) := by
  obtain ⟨hn₀,hn⟩ := mem_Icc.mp hn
  have hn' := Nat.ne_of_gt hn₀
  rw [← prod_subset (in_primes hn) (by
    intro p hp h
    have := supported.outside (P := n.primeFactors) (w := n) ⟨hn₀,Subset.refl _⟩ h
    simp [term,this])]
  calc
    _ = ∏ p ∈ n.primeFactors, 1 / ((p:ℝ) * ((p:ℝ)^n.factorization p)^σ) := by
      rw [prod_div_distrib,prod_const_one,prod_mul_distrib,finsetProd_rpow _ _ (by intros; positivity)]
      simp only [mass,ABC.radical, Nat.cast_prod,id_eq]
      have h := congrArg (fun q : ℕ => (q:ℝ)) (Nat.prod_primeFactors_pow_factorization hn')
      simp only [Nat.cast_prod,Nat.cast_pow] at h
      rw [← h]
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have h : n.factorization p ≠ 0 := by
        exact Finsupp.mem_support_iff.mp hp
      rw [term,ite_eq_right h,← rpow_natCast_mul (by positivity),mul_comm _ σ,rpow_mul_natCast (by positivity)]

private lemma expansion (N : ℕ) (σ : ℝ) :
    total σ N ≤ ∏ p ∈ N.primesLE, ∑ j ∈ range (N+1), term σ p j := by
  classical
  let code := fun n p (_ : p ∈ N.primesLE) => Nat.factorization n p
  let f := fun (q : ∀ p ∈ N.primesLE, ℕ) =>
    ∏ p ∈ N.primesLE.attach, term σ p.val (q p.val p.property)
  have he : Set.InjOn code (Icc 1 N : Finset ℕ) := by
    intro n hn m hm h
    obtain ⟨hn₀,hn⟩ := mem_Icc.mp hn
    obtain ⟨hm₀,hm⟩ := mem_Icc.mp hm
    apply Nat.eq_of_factorization_eq (Nat.ne_of_gt hn₀) (Nat.ne_of_gt hm₀)
    intro p
    by_cases hp : p ∈ N.primesLE
    · exact congrFun (congrFun h p) hp
    · exact ((show supported N.primesLE n from ⟨hn₀,in_primes hn⟩).outside hp).trans
        ((show supported N.primesLE m from ⟨hm₀,in_primes hm⟩).outside hp).symm
  have hs : (Icc 1 N).image code ⊆ N.primesLE.pi (fun _ => range (N+1)) := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
    obtain ⟨hn₀,hn⟩ := mem_Icc.mp hn
    exact mem_pi.mpr fun p _ => mem_range.mpr
      ((Nat.factorization_lt p (Nat.ne_of_gt hn₀)).trans_le (by omega))
  rw [prod_sum]
  change total σ N ≤ ∑ q ∈ _, f q
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := f) (by
    intro q _ _
    exact prod_nonneg (fun _ _ => term_nonneg ..)))
  rw [sum_image he,total]
  apply le_of_eq
  apply sum_congr rfl
  intro n hn
  rw [mass_eq hn]
  exact (prod_attach _ (fun p => term σ p (n.factorization p))).symm

lemma geometric_bound (N : ℕ) {y : ℝ} (hy : 1 < y) :
    ∑ j ∈ range N, 1/y^(j+1) ≤ 1/(y-1) := by
  have hp := zero_lt_one.trans hy
  rw [le_div_iff₀ (sub_pos.mpr hy),sum_mul]
  calc
    _ = ∑ j ∈ range N, (1/y^j - 1/y^(j+1)) := by
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      field_simp
    _ ≤ _ := by
      rw [sum_range_sub' (fun j => 1/y^j)]
      simp only [pow_zero,div_one]
      exact sub_le_self _ (by positivity)

theorem euler (hσ : 0 < σ) (N : ℕ) :
    total σ N ≤ ∏ p ∈ N.primesLE, (1 + 1/(σ*((p:ℝ)*log p))) := by
  refine (expansion N σ).trans (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => term_nonneg ..) ?_)
  intro p hp
  have hh : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have hp₀ := zero_lt_one.trans hh
  have hl := log_pos hh
  rw [sum_range_succ']
  simp only [term,Nat.succ_ne_zero,ite_false,ite_true,add_comm _ (1:ℝ)]
  apply add_le_add_right
  have he : log p * σ ≤ (p:ℝ)^σ - 1 := by
    rw [rpow_def_of_pos hp₀]
    linarith only [add_one_le_exp (log p * σ)]
  calc
    _ = (1/(p:ℝ)) * ∑ j ∈ range N, 1/((p:ℝ)^σ)^(j+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (geometric_bound N (one_lt_rpow hh hσ)) (by positivity)).trans ?_
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left he hp₀.le)

end TruthMines.Results.AbcDensity
