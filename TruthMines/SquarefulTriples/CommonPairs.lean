import TruthMines.SquarefulTriples.ErrorExponent

/-!
# Many common neighbours

Count ordered pairs of distinct primes sharing a neighbour. Keeping the
order increasing will avoid any multiplicity from prime factorization.
-/

open Filter Finset Real

noncomputable section

namespace SquarefulTriples.Rectangles

variable {α β : Type*}

def pairs (S : Finset ℕ) := (S ×ˢ S).filter fun z => z.1 < z.2

lemma mem_pairs {S : Finset ℕ} {a : ℕ × ℕ} :
    a ∈ pairs S ↔ (a.1 ∈ S ∧ a.2 ∈ S) ∧ a.1 < a.2 := by simp [pairs]

open scoped Classical in
def edges (T : Finset β) (S : Finset α) (P : β → α → Prop) : ℝ :=
  ∑ t ∈ T, (#(S.filter (P t)) : ℝ)

open scoped Classical in
lemma edges_card (T : Finset β) (S : Finset α) (P : β → α → Prop) :
    edges T S P = (#((T ×ˢ S).filter fun z => P z.1 z.2) : ℝ) := by
  rw [← sum_boole,sum_product]
  simp only [edges,sum_boole]

lemma edges_flip (T : Finset β) (S : Finset α) (P : β → α → Prop) :
    edges T S P = edges S T fun s t => P t s := by
  classical
  rw [edges_card,edges_card,← sum_boole,← sum_boole,sum_product,sum_product,sum_comm]

open scoped Classical in
lemma pair_edges (T : Finset β) (S : Finset ℕ) (P : β → ℕ → Prop) :
    edges (pairs S) T (fun z t => P t z.1 ∧ P t z.2) =
      (∑ t ∈ T, ((#(S.filter (P t)) : ℝ) ^ 2) - edges T S P)/2 := by
  classical
  rw [edges_flip,edges,edges,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun t _ => ?_
  trans (#(pairs (S.filter (P t))) : ℝ)
  · congr 2
    ext x; simp only [mem_filter,mem_pairs]; tauto
  rw [pairs,card_product_filter_lt,Nat.cast_choose_two]
  ring

lemma common_pairs (T : Finset β) (S : Finset ℕ) (P : β → ℕ → Prop) {M d : ℝ}
    (hM : 0 < M) (hT : (#T : ℝ) ≤ M) (hd : 0 < d) (hs : 2 ≤ d^2 * #S)
    (he : d * #S * M ≤ edges T S P) :
    d^2/4 * (#S : ℝ)^2 * M ≤ edges (pairs S) T (fun z t => P t z.1 ∧ P t z.2) := by
  classical
  let F (t : β) := (#(S.filter (P t)) : ℝ)
  let V := ∑ t ∈ T, F t ^ 2
  have hc : (edges T S P)^2 ≤ (#T : ℝ)*V := by
    simpa [edges,V,F] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) F
  have hv : 0 ≤ V := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ : d^2*(#S:ℝ)^2*M ≤ V := by
    apply le_of_mul_le_mul_left _ hM
    calc
      _ = (d*#S*M)^2 := by ring
      _ ≤ (edges T S P)^2 := pow_le_pow_left₀ (by positivity) he _
      _ ≤ (#T:ℝ)*V := hc
      _ ≤ M*V := mul_le_mul_of_nonneg_right hT hv
  have hu : edges T S P ≤ (#S:ℝ)*M := by
    refine le_trans (sum_le_card_nsmul T F (#S:ℝ) (fun _ _ =>
      Nat.cast_le.mpr (card_filter_le _ _))) ?_
    rw [nsmul_eq_mul,mul_comm]
    gcongr
  rw [pair_edges]
  change _ ≤ (V-edges T S P)/2
  linarith only [h₁,hu,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (#S:ℝ)*M)]

end SquarefulTriples.Rectangles
