module

public import TruthMines.Results.StanleyIdeal.Words

/-!
# Too few outside endpoints

If each word were assigned a different outside endpoint, one could
recover the original word after overwriting the forgotten symbol by an
arbitrary letter. The auxiliary information is just the position of
that symbol, strictly cheaper than a letter.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset

open Function
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {K : Set (Finset V)} [Fintype (Missing K)]

theorem too_few (s : Word K → Missing K) :
    ¬ Injective (fun w => liftSet (label w) (s w).val) := by
  intro hi
  let encode : Word K × Letter K → Word K × Missing K :=
    fun (w,c) => (update w (s w) c, s w)
  have he : Injective encode := by
    rintro ⟨w,c⟩ ⟨z,d⟩ h
    have hu : update w (s w) c = update z (s z) d := congrArg Prod.fst h
    have hs : s w = s z := congrArg Prod.snd h
    have hw : w = z := by
      apply hi
      change liftSet (label w) (s w).val = liftSet (label z) (s z).val
      rw [← forget w (s w) c, hu, hs, forget]
    subst z
    have hc : c = d := by simpa using congrFun hu (s w)
    rw [hc]
  have hc := Fintype.card_le_of_injective encode he
  rw [Fintype.card_prod, Fintype.card_prod] at hc
  have hn : 0 < Fintype.card (Word K) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => none⟩
  have hlt : Fintype.card (Missing K) < Fintype.card (Letter K) := by
    simp [Letter]
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_left hlt hn)

end TruthMines.Results.StanleyIdeal
