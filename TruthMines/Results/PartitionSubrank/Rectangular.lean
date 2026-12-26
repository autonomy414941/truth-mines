module

public import TruthMines.Results.PartitionSubrank.Boxes

/-! Ordinary multilinear Ramsey numbers allow arbitrary finite-dimensional
spaces of unequal dimensions. Work inside subspaces of the threshold
dimension and carry both conclusions back along the inclusions. -/

@[expose] public section

namespace TruthMines.Results.PartitionSubrank
open Module

variable {n s t : ℕ} {K : Type} [Field K] [Infinite K]
  {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)] {W : Type} [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

theorem rectangular_ramsey_proof (hn : 0 < n) (F : MultilinearMap K V W)
    (hd : ∀ i, ((t+1)^n - 2^n) * s^(n-1) + s ≤ finrank K (V i)) :
    (∃ v : ∀ i, Fin s → V i, (∀ i, LinearIndependent K (v i)) ∧
      ∀ x : ∀ i, V i, (∀ i, x i ∈ Submodule.span K (Set.range (v i))) → F x = 0) ∨
    (∃ y : ∀ i, Fin t → V i, (∀ i, LinearIndependent K (y i)) ∧
      LinearIndependent K (fun f : Fin n → Fin t => F (fun i => y i (f i)))) := by
  let m := ((t+1)^n - 2^n) * s^(n-1) + s
  choose e he using fun i => finrank_le_iff_exists_linearMap.mp
    (show finrank K (Fin m → K) ≤ finrank K (V i) by rw [finrank_fin_fun]; exact hd i)
  let b := (finBasis K W).equivFun
  let G := b.toLinearMap.compMultilinearMap (F.compLinearMap e)
  rcases box_ramsey_proof (s := s) (t := t) hn G (by rw [Fintype.card_fin]) with
    ⟨v,hv,hz⟩ | ⟨y,hy,hi⟩
  · refine Or.inl ⟨fun i => ⇑(e i) ∘ v i,fun i =>
      (hv i).map' _ (LinearMap.ker_eq_bot.mpr (he i)),fun x hx => ?_⟩
    have hh (i) : ∃ z ∈ Submodule.span K (Set.range (v i)), e i z = x i := by
      have hm := hx i
      rw [Set.range_comp,← Submodule.map_span] at hm
      exact Submodule.mem_map.mp hm
    choose z hz' he' using hh
    rw [← show (fun i => e i (z i)) = x from funext he']
    exact b.map_eq_zero_iff.mp (hz z hz')
  · refine Or.inr ⟨fun i => ⇑(e i) ∘ y i,fun i =>
      (hy i).map' _ (LinearMap.ker_eq_bot.mpr (he i)),?_⟩
    exact LinearIndependent.of_comp b.toLinearMap hi

end TruthMines.Results.PartitionSubrank
