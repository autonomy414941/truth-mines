import TruthMines.PartitionSubrank.Box

/-! Ordinary subrank over the original field. The first n linear maps
are specified by their columns. The last is a linear map of outputs. -/

open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.PartitionSubrank
noncomputable section

variable {n r : ℕ} {B ι ο K : Type} [Field K] [Fintype ι]

theorem universal {T : Tensor n ι ο K} (h : Complete T B) :
    ∃ y : Fin n → B → ι → K, ∀ (D : Type) (W : Tensor n B D K),
      ∃ L : (ο → K) →ₗ[K] (D → K), ∀ j, L (grid T y j) = W j := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨R,hR⟩ := (Finsupp.linearCombination K (grid T y)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hy)
  refine ⟨y,fun D W => ⟨Finsupp.linearCombination K W ∘ₗ R, fun j => ?_⟩⟩
  have he := DFunLike.congr_fun hR (Finsupp.single j 1)
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at he
  rw [LinearMap.comp_apply,he,Finsupp.linearCombination_single,one_smul]

def unitTable (K : Type) [Field K] (n r : ℕ) : Tensor n (Fin r) (Fin r) K :=
  fun j k => if j = fun _ => k then 1 else 0

def HasUnit (T : Tensor n ι ο K) (r : ℕ) : Prop :=
  ∃ (y : Fin n → Fin r → ι → K) (L : (ο → K) →ₗ[K] (Fin r → K)),
    ∀ j, L (grid T y j) = unitTable K n r j

def subrank (T : Tensor n ι ο K) : ℕ := sSup {r | HasUnit T r}

theorem unit_le [Fintype ο] (hn : 0 < n) {T : Tensor n ι ο K} (h : HasUnit T r) :
    r ≤ Fintype.card ο := by
  obtain ⟨y,L,hL⟩ := h
  let v (k : Fin r) := grid T y (fun _ => k)
  have he : L ∘ v = ⇑(Pi.basisFun K (Fin r)) := by
    funext k l
    rw [Function.comp_apply,show v k = _ from rfl,hL,Pi.basisFun_apply]
    have hi : ((fun _ : Fin n => k) = fun _ => l) ↔ k = l :=
      ⟨fun h => congrFun h ⟨0,hn⟩,fun h => by rw [h]⟩
    simp [unitTable,hi,Pi.single_apply,eq_comm]
  have hv : LinearIndependent K v :=
    LinearIndependent.of_comp L (he.symm ▸ (Pi.basisFun K (Fin r)).linearIndependent)
  simpa [Module.finrank_pi] using hv.fintype_card_le_finrank

theorem subrank_bound [Fintype ο] [Infinite K] (hn : 0 < n) (T : Tensor n ι ο K) :
    rank T + 2^n ≤ (subrank T + 2)^n := by
  have hh : ¬ Complete T (Fin (subrank T + 1)) := by
    intro hc
    obtain ⟨y,hy⟩ := universal hc
    have hu : HasUnit T (subrank T + 1) := ⟨y,hy _ (unitTable K _ _)⟩
    have hb : BddAbove {r | HasUnit T r} := ⟨Fintype.card ο,fun _ h => unit_le hn h⟩
    exact (Nat.not_succ_le_self (subrank T)) (le_csSup hb hu)
  simpa using bound hn T hh

end
end TruthMines.PartitionSubrank
