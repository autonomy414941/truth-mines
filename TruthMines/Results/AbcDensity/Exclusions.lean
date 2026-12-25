module

public import TruthMines.Results.AbcDensity.Prescription

/-!
# The cost of the local exclusions

Pay a fixed amount for three auxiliary primes. The selected primes
cost the sum of their reciprocals. The entire pool costs only the
sum of reciprocal squares, apart from the boundary terms.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

def anchors : Finset ℕ := {101,103,107}

lemma anchors_prime (p : ℕ) (hp : p ∈ anchors) : p.Prime ∧ 100 ≤ p ∧ p ≤ 107 := by
  simp only [anchors,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

def constraints (s : Finset ℕ) (e : ℕ) : Finset Pair := s.image (fun p => (p,e))

def tests (P S : Finset ℕ) : Finset Pair :=
  constraints anchors 1 ∪ (constraints S 1 ∪ constraints P 2)

lemma mem_constraints {p e : ℕ} {S : Finset ℕ} (h : p ∈ S) : (p,e) ∈ constraints S e :=
  mem_image.mpr ⟨p,h,rfl⟩

lemma mem_anchor {p : ℕ} {P S : Finset ℕ} (h : p ∈ anchors) : (p,1) ∈ tests P S :=
  mem_union.mpr (.inl (mem_constraints h))

lemma mem_selected {p : ℕ} {P S : Finset ℕ} (h : p ∈ S) : (p,1) ∈ tests P S :=
  mem_union.mpr (.inr (mem_union.mpr (.inl (mem_constraints h))))

lemma mem_pool {p : ℕ} {P S : Finset ℕ} (h : p ∈ P) : (p,2) ∈ tests P S :=
  mem_union.mpr (.inr (mem_union.mpr (.inr (mem_constraints h))))

variable {P S : Finset ℕ} {Z : ℝ} {J n : ℕ}

lemma tests_prime (hP : ∀ p ∈ P, p.Prime) (hs : S ⊆ P) : ∀ j ∈ tests P S, j.1.Prime := by
  intro j hj
  simp only [tests,mem_union,constraints,mem_image] at hj
  rcases hj with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact (anchors_prime p hp).1
  · exact hP p (hs hp)
  · exact hP p hp

lemma price_union (hZ : 0 ≤ Z) (s t : Finset Pair) :
    price (s ∪ t) Z ≤ price s Z + price t Z := by
  unfold price
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))

lemma price_constraints (Z : ℝ) (s : Finset ℕ) (e : ℕ) :
    price (constraints s e) Z = (∑ p ∈ s, 1/(p:ℝ)^e) + #s*(1/Z) := by
  unfold price constraints
  rw [sum_image (by exact fun _ _ _ _ h => (Prod.mk.inj h).1)]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]

lemma price_first (s : Finset ℕ) {J : ℕ} (hJ : 0 < J) (hl : ∀ p ∈ s, J ≤ p) (Z : ℝ) :
    price (constraints s 1) Z ≤ #s*(1/(J:ℝ) + 1/Z) := by
  rw [price_constraints,mul_add]
  apply add_le_add_left
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := s) (f := fun (p : ℕ) => 1/(p:ℝ)^1) (g := fun _ => 1/(J:ℝ)) (by
      intro p hp
      rw [pow_one]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hJ) (Nat.cast_le.mpr (hl p hp)))

lemma price_pool (hJ : 2 ≤ J) (hl : ∀ p ∈ P, J ≤ p) (Z : ℝ) :
    price (constraints P 2) Z ≤ 1 / ((J:ℝ)-1) + #P*(1/Z) := by
  rw [price_constraints]
  apply add_le_add_left
  let T := J + P.sup id + 1
  have he : P ⊆ Ico J T := by
    intro p hp
    have hh : p ≤ P.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hl p hp,by unfold T; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg he (fun p _ _ => by positivity)).trans
    (inv_sq_tail hJ (by unfold T; omega))

def sieveBudget (J n : ℕ) (Z R : ℝ) : ℝ :=
  3*(1/100 + 1/Z) + (n*(1/(J:ℝ) + 1/Z) + (1/((J:ℝ)-1) + R*(1/Z)))

theorem tests_cost (hZ : 0 < Z) (hJ : 2 ≤ J) (hl : ∀ p ∈ P, J ≤ p) (hs : S ⊆ P)
    (hn : #S ≤ n) {R : ℝ} (hR : (#P:ℝ) ≤ R) :
    price (tests P S) Z ≤ sieveBudget J n Z R := by
  have ha := price_first anchors (by decide : 0 < 100) (fun p hp => (anchors_prime p hp).2.1) Z
  rw [show #anchors = 3 by decide] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have he := price_first S (by omega : 0 < J) (fun p hp => hl p (hs hp)) Z
  have hh : price (constraints S 1) Z ≤ n*(1/(J:ℝ) + 1/Z) :=
    he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))
  exact (price_union hZ.le ..).trans (add_le_add ha ((price_union hZ.le ..).trans
    (add_le_add hh ((price_pool hJ hl Z).trans (by gcongr)))))

lemma covers_of_support {M : Level} (h : M.index.primeFactors ⊆ anchors ∪ S) (P : Finset ℕ) :
    M.Covers (tests P S) := by
  refine ⟨⟨(101,1),mem_anchor (by decide)⟩,?_⟩
  intro p hp hd
  exact (mem_union.mp (h (Nat.mem_primeFactors.mpr ⟨hp,hd,M.index_pos.ne'⟩))).elim
    mem_anchor mem_selected

end TruthMines.Results.AbcDensity
