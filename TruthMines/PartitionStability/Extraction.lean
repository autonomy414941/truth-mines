import TruthMines.PartitionStability.Normalize

/-! Recover at most 2^n partition terms per pivot. An empty set of
derivatives on the pivot error gives the zero term, since it vanishes
at the base point. -/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K ι ο A : Type} [Field K] [Fintype A] {n p : ℕ}

theorem split_derivatives [Nonempty ι] (hn : 0 < n) (e : Fin n × ι → V) (b : V → K)
    (R : MvPolynomial V K) (H : ο → MvPolynomial V K) (hr : eval b R = 0)
    (u v : List (Fin n)) (hd : ∀ i ∈ u, i ∉ v) :
    ∃ P : Piece n ι ο K, ∀ x o, P.entry x o =
      eval b (diff (fun i => e (i,x i)) u R) *
      eval b (diff (fun i => e (i,x i)) v (H o)) := by
  by_cases hu : u = []
  · have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact ⟨⟨⟨univ,univ_nonempty,fun _ => 0⟩,fun _ _ => 0⟩,by simp [Piece.entry,hu,diff,hr]⟩
  apply piece_of_local u.toFinset (by simpa using hu)
  · intro x y he
    exact congrArg (eval b) (diff_congr _ _ _ (fun i hi =>
      congrArg (fun j => e (i,j)) (he i (List.mem_toFinset.mpr hi))) R)
  intro x y he o
  exact congrArg (eval b) (diff_congr _ _ _ (fun i hi =>
    congrArg (fun j => e (i,j)) (he i (fun h => hd i (List.mem_toFinset.mp h) hi))) (H o))

theorem decompose [Nonempty ι] (hn : 0 < n) (e : Fin n × ι → V)
    (T : Tensor n ι ο K) (b : V → K) (R : A → MvPolynomial V K)
    (H : ο → A → MvPolynomial V K) (hr : ∀ k, eval b (R k) = 0)
    (h : ∀ x o, T x o = ∑ k, eval b (diff (fun i => e (i,x i)) univ.toList (R k * H o k))) :
    rank T ≤ Fintype.card A * 2^n := by
  obtain ⟨I,hI,u,v,hc,hu,he⟩ := distribute V K (univ : Finset (Fin n)).toList univ.nodup_toList
  choose P hP using fun t : A × I => split_derivatives hn e b (R t.1) (fun o => H o t.1)
    (hr t.1) (u t.2) (v t.2) (hu t.2).2.2
  have hh : Represents P T := by
    intro x o
    rw [h, Fintype.sum_prod_type]
    simp only [he,map_sum,map_mul,hP]
  simpa [hc] using rank_le hh

theorem extract [Fintype ι] [Infinite K] [CharP K p] (hp : 0 < p) (hn : 0 < n)
    (T : Tensor n ι ο K) (e : Fin n × ι → V) (he : Function.Injective e)
    (y : Fin n → ι → MvPolynomial V K) (q : Fin n → MvPolynomial V K)
    (t : Finset (Fin n × ι)) (hq : ∀ i, q i ≠ 0)
    (hy : ∀ i j, (i,j) ∉ t → y i j = q i * X (e (i,j))) (hz : ∀ o, polynomial T y o = 0) :
    rank T ≤ t.card * 2^n := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let P : Empty → Piece n ι ο K := Empty.elim
    have hh : Represents P T := fun x => isEmptyElim (x ⟨0,hn⟩)
    exact (rank_le hh).trans (by simp)
  | inr h =>
    obtain ⟨b,a,R,hb,hr,hi⟩ := errors e y q t hq hy
    obtain ⟨H,hH⟩ := normalize hp e he T a R _ b hb
      (fun o => ideal_member T e y q a _ hi o (hz o))
    simpa using decompose hn e T b R H hr hH

end
end TruthMines.PartitionStability
