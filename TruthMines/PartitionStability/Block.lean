import TruthMines.PartitionStability.Copies

/-!
Project the simultaneous solution onto a block with few pivots.
Infinitude upgrades pointwise vanishing to a polynomial identity.
-/

open Finset MvPolynomial Module

namespace TruthMines.PartitionStability

noncomputable section

variable {V K E I ι ο A : Type} [Field K] [Field E] [Algebra K E] [Fintype I] [Fintype ι]
  {n : ℕ}

omit [Fintype ι] in
theorem cheap [Nonempty I] (p : Finset (Fin n × I × ι)) (r : ℕ)
    (hp : p.card ≤ r * Fintype.card I) :
    ∃ (b : I) (t : Finset (Fin n × ι)), t.card ≤ r ∧
      ∀ i j, (i,j) ∉ t → (i,b,j) ∉ p := by
  classical
  let f (z : Fin n × I × ι) := z.2.1
  have he : p.card = ∑ b, (p.filter (fun z => f z = b)).card :=
    card_eq_sum_card_fiberwise (fun z _ => mem_univ (f z))
  obtain ⟨b,hb⟩ : ∃ b, (p.filter (fun z => f z = b)).card ≤ r := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (univ_nonempty (α := I)) (fun b _ => h b)
    rw [← he,sum_const,card_univ,smul_eq_mul,mul_comm] at hh
    exact hp.not_gt hh
  refine ⟨b,(p.filter (fun z => f z = b)).image (fun z => (z.1,z.2.2)),
    card_image_le.trans hb,fun i j h h' => ?_⟩
  exact h (mem_image.mpr ⟨(i,b,j),mem_filter.mpr ⟨h',rfl⟩,rfl⟩)

def polynomial (T : Tensor n ι ο K) (y : Fin n → ι → MvPolynomial V K) (o : ο) :=
  ∑ f, C (T f o) * ∏ i, y i (f i)

theorem block [Infinite K] [FiniteDimensional K E] [Fintype A] [Nonempty I]
    (T : Tensor n ι ο K) (P : A → Piece n ι ο E) (h : Represents P (change E T))
    (w : I → E) (hw : Copies n K w) (r : ℕ) (hd : finrank K E ≤ r * Fintype.card I) :
    ∃ (e : Fin n × ι → Fin n × I × ι) (y : Fin n → ι → MvPolynomial (Fin n × I × ι) K)
        (q : Fin n → MvPolynomial (Fin n × I × ι) K) (t : Finset (Fin n × ι)),
      Function.Injective e ∧ (∀ i, q i ≠ 0) ∧ t.card ≤ Fintype.card A * r ∧
      (∀ i j, (i,j) ∉ t → y i j = q i * X (e (i,j))) ∧ ∀ o, polynomial T y o = 0 := by
  obtain ⟨y,q,p,hq,hp,hy,hg⟩ := chart w (fun a => (P a).toCut)
    (fun i j => (X (i,j) : MvPolynomial (Fin n × I × ι) K))
  obtain ⟨b,t,ht,hb⟩ := cheap p (Fintype.card A * r)
    (by rw [mul_assoc]; exact hp.trans (Nat.mul_le_mul_left _ hd))
  refine ⟨fun z => (z.1,b,z.2),fun i j => y i (b,j),q,t,
    fun x z h => by simpa [Prod.ext_iff] using h,hq,ht,fun i j hij => hy i _ (hb _ _ hij),?_⟩
  intro o
  apply MvPolynomial.funext
  intro z
  have he := hw ι ο T (spec y z) o (h.zero _ (hg z) o) b
  simpa only [polynomial,map_sum,map_mul,map_prod,eval_C,map_zero,contract,spec] using he

end
end TruthMines.PartitionStability
