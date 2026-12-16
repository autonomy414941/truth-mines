import TruthMines.ExponentialRank.Forms

/-! Degree-preserving comparison with restriction to the graph plane. -/

namespace TruthMines.ExponentialRank
open SharpBias Finset Submodule
noncomputable section

variable {K A I S J P L : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype P] [DecidableEq P]

theorem plain_prod {f : S → A} (V : Submodule K A) (s : Finset S) (h : ∀ i, f i ∈ V) :
    ∏ i ∈ s, f i ∈ V ^ #s := by
  simpa using prod_mem_powers V s f (fun _ => 1) (fun i _ => by simpa using h i)

variable (e : I ≃ P ⊕ L) (b : L → P → K) (x : I → A)

omit [Fintype P] [DecidableEq P] in
theorem head_le : lin K (headVec e x) ≤ lin K x := lin_le fun _ => lin_mem _ _

theorem prod_difference [Fintype S] (f : S → I) :
    (∏ i, x (f i)) - ∏ i, rise e b (headVec e x) (f i) ∈
      lin K (residual e b x) * lin K x ^ (Fintype.card S - 1) := by
  classical
  let y := rise e b (headVec e x)
  have hy : ∀ i, y i ∈ lin K x := fun i => head_le e x (rise_mem e b _ i)
  rw [← card_univ]
  generalize (univ : Finset S) = s
  change (∏ i ∈ s, x (f i)) - ∏ i ∈ s, y (f i) ∈ _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.add_sub_cancel]
    rw [show ∀ a b c d : A, a * b - c * d = (a - c) * b + (b - d) * c by
      intros; ring]
    refine add_mem (mul_mem_mul (diff_mem e b x _) (plain_prod (lin K x) s
      (fun i => lin_mem x (f i)))) ?_
    by_cases hs : s = ∅
    · simp [hs]
    have hm := mul_mem_mul ih (hy (f i))
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))]
      at hm
    exact hm

theorem span_prod {m : ℕ} {U : Submodule K A} (h : ∀ f : Fin m → I, ∏ i, x (f i) ∈ U) :
    lin K x ^ m ≤ U := by
  unfold lin
  rw [span_pow, span_le]
  intro a ha
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp ha
  choose g hg using hf
  simpa only [SetLike.mem_coe, ← funext hg] using h g

theorem split_power (m : ℕ) : lin K x ^ m ≤
    lin K (residual e b x) * lin K x ^ (m-1) ⊔ lin K (headVec e x) ^ m := by
  apply span_prod
  intro f
  have hh := add_mem_sup (prod_difference e b x f)
    (plain_prod (lin K (headVec e x)) univ (fun i => rise_mem e b _ (f i)))
  simpa using hh

variable [Fintype S] [Fintype J]

theorem value_mem (a : J → S → I) (t : J → K) (h : value a t x = 0) :
    value a t (rise e b (headVec e x)) ∈
      lin K (residual e b x) * lin K x ^ (Fintype.card S - 1) := by
  have hh : value a t x - value a t (rise e b (headVec e x)) ∈
      lin K (residual e b x) * lin K x ^ (Fintype.card S - 1) := by
    unfold value
    rw [← sum_sub_distrib]
    apply Submodule.sum_mem
    intro j _
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (prod_difference e b x _)
  simpa [h] using hh

end
end TruthMines.ExponentialRank
