import TruthMines.PartitionSubrank.Prefixes

/-! Build an independent list killing each scalar factor on increasing
tuples. At the step with k old vectors one equation per cut and per
increasing prefix of length equal to its last slot suffices. -/

open Finset
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.PartitionSubrank
noncomputable section

variable {n k s : ℕ} {ι ο K A : Type} [Field K] [Fintype ι] [Fintype A]

private def Good (c : A → Cut n ι K) (k : ℕ) (v : ℕ → ι → K) : Prop :=
  ∀ (a : A) (f : Fin n → ℕ), StrictMono f → f (c a).last < k →
    (c a).eval (fun i => v (f i)) = 0

private theorem next (c : A → Cut n ι K) (v : ℕ → ι → K)
    (hv : LinearIndependent K (fun i : Fin k => v i.val)) (hg : Good c k v)
    (hs : k < s) (hd : Fintype.card A * choices s n + s ≤ Fintype.card ι) :
    ∃ z, LinearIndependent K (fun i : Fin (k+1) => Function.update v k z i.val) ∧
      Good c (k+1) (Function.update v k z) := by
  let I := Σ a : A, Words (c a).last.val k
  have hc : Fintype.card I ≤ Fintype.card A * choices s n := by
    rw [Fintype.card_sigma]
    apply (sum_le_sum (g := fun _ => choices s n) ?_).trans (by simp)
    intro a _
    rw [Fintype.card_finset_len,Fintype.card_fin]
    exact choices_le hs (c a).last.isLt
  let M (p : I) := (c p.1).row (fun j => v (prior (c p.1).last p.2 j))
  obtain ⟨z,hz,he⟩ := fresh _ hv M (by omega)
  refine ⟨z,?_,?_⟩
  · have eq : (fun i : Fin (k+1) => Function.update v k z i.val) =
        Fin.snoc (fun i : Fin k => v i.val) z := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      simp [Function.update_of_ne j.isLt.ne]
    rw [eq]
    exact hv.finSnoc hz
  intro a f hf hf'
  rcases Nat.lt_succ_iff.mp hf' |>.eq_or_lt with heq | hlt
  · obtain ⟨p,hp⟩ := prior_exists (c a).last f hf heq
    have hh := he (⟨a,p⟩ : I)
    unfold M at hh
    rw [← Cut.linear] at hh
    refine ((c a).congr _ _ ?_).trans hh
    intro i hi
    rcases hi.eq_or_lt with hi | hi
    · subst i
      simp [heq]
    rw [Function.update_of_ne (show f i ≠ k by rw [← heq]; exact (hf hi).ne),
      Function.update_of_ne hi.ne,hp i hi]
  · refine ((c a).congr _ _ ?_).trans (hg a f hf hlt)
    intro i hi
    exact Function.update_of_ne (lt_of_le_of_lt (hf.monotone hi) hlt).ne _ _

/-- The basis condition for total isotropy of an alternating map.
For an arbitrary map this asks only for vanishing on increasing words. -/
def OrderedZero (T : Tensor n ι ο K) (s : ℕ) : Prop :=
  ∃ v : Fin s → ι → K, LinearIndependent K v ∧
    ∀ f : Fin n → Fin s, StrictMono f → ∀ o, contract T (fun i => v (f i)) o = 0

theorem isotropic [Fintype ο] (hn : 0 < n) (T : Tensor n ι ο K)
    (hd : rank T * choices s n + s ≤ Fintype.card ι) : OrderedZero T s := by
  obtain ⟨A,hA,P,hc,hP⟩ := attained hn T
  let c (a : A) := (P a).toCut
  have hh (k : ℕ) (hk : k ≤ s) : ∃ v : ℕ → ι → K,
      LinearIndependent K (fun i : Fin k => v i.val) ∧ Good c k v := by
    induction k with
    | zero => exact ⟨0,linearIndependent_empty_type,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨v,hv,hg⟩ := ih (by omega)
      obtain ⟨z,hz,he⟩ := next c v hv hg hk
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _).trans hd)
      exact ⟨_,hz,he⟩
  obtain ⟨v,hv,hg⟩ := hh s le_rfl
  refine ⟨_,hv,fun f hf o => hP.zero _ ?_ o⟩
  exact fun a => hg a (fun i => (f i).val) (fun _ _ he => hf he) (f _).isLt

end
end TruthMines.PartitionSubrank
