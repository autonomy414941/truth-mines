module

public import TruthMines.Results.ExtremalEmbedding.Pivot
import TruthMines.Results.IntersectionEmbedding.Paths
import TruthMines.Core.Combinatorics.ExtremalSetFamily
public import TruthMines.Results.ExtremalEmbedding.Traces

/-!
# Increasing the dimension required of every extremal realization

At the step inserting the common pivot, all old positive entries are
present and all old zeros are still absent. The upper endpoints of edges
in this direction therefore realize the previous table. A full row makes
the choice of orientation possible at the next step.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open Finset IntersectionEmbedding TruthMines.Core.Combinatorics.ExtremalSetFamily

variable {R X : Type} {Z : R → X → Prop}

private def addFull (Z : R → X → Prop) : Option R → X → Prop
  | none, _ => True
  | some r, x => Z r x

private theorem free_addFull (hz : CrownFree Z) : CrownFree (addFull Z) := by
  intro r x h
  have old (i) : ∃ t, r i = some t := by
    cases he : r i with
    | none => exact ((h i i).mp (by rw [he]; trivial) rfl).elim
    | some t => exact ⟨t, rfl⟩
  choose t ht using old
  apply hz t x
  intro i j
  have he := h i j
  rw [ht] at he
  exact he

private theorem step [Finite R] [Finite X] (hz : CrownFree Z)
    {r₀ : R} (htop : ∀ x, Z r₀ x) :
    ∃ (T Y : Type) (_ : Finite T) (_ : Finite Y) (A : T → Y → Prop), CrownFree A ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] (f : Y ↪ W) (D : Finset (Finset W)),
        Realizes D f A → CanGrow D → ∃ (i : W) (g : X ↪ W), Realizes (edges i D) g Z := by
  obtain ⟨T, Y, hT, hY, A, ha, hp⟩ := exists_pivot hz
  refine ⟨T, Y, hT, hY, A, ha, ?_⟩
  intro W _ _ f D hd hg
  unfold Realizes at hd
  choose s hs hrow using hd
  choose w hw using fun t => hg.insertion_times (s t) (hs t)
  obtain ⟨i, e, u, hu⟩ := hp fun t y => w t (f y)
  have ne (x) : f (e x) ≠ f i := by
    intro he
    have h := ((hu r₀).2 x).1.mpr (htop x)
    rw [f.injective he] at h
    exact (hu r₀).1 h
  refine ⟨f i, e.trans f, fun r => ?_⟩
  obtain ⟨hi, hcopy⟩ := hu r
  have hn : f i ∉ s (u r) := fun h => hi ((hrow _ _).mp h)
  obtain ⟨t, ht, hsub, hni, hins, _, hlate⟩ := hw (u r) (f i) hn
  refine ⟨insert (f i) t, mem_edges.mpr ⟨mem_insert_self .., hins, by rwa [erase_insert hni]⟩,
    fun x => ?_⟩
  have he : f (e x) ∈ s (u r) ↔ Z r x := (hrow _ _).trans (hcopy x).1
  change f (e x) ∈ insert (f i) t ↔ _
  rw [mem_insert, or_iff_right (ne x)]
  refine ⟨fun h => by_contra fun hzero => ?_, fun h => hsub (he.mpr h)⟩
  exact hlate _ (he.not.mpr hzero) ((hcopy x).2 hzero) h

/-- An arbitrary extremal family realizing the table, even on a subset of
its coordinates, must have VC dimension at least k. -/
theorem exists_obstruction (k : ℕ) :
    ∃ (R X : Type) (_ : Finite R) (_ : Finite X) (Z : R → X → Prop), CrownFree Z ∧
      (∃ r, ∀ x, Z r x) ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] (e : X ↪ W) (D : Finset (Finset W)),
        Realizes D e Z → D.card = D.shatterer.card → k ≤ D.vcDim := by
  induction k with
  | zero =>
    refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ _ => True,
      fun _ _ h => (h 0 0).mp trivial rfl, ⟨(), fun _ => trivial⟩, ?_⟩
    exact fun _ _ _ _ => Nat.zero_le _
  | succ k ih =>
    obtain ⟨R, X, hR, hX, Z, hz, ⟨r₀, htop⟩, lower⟩ := ih
    obtain ⟨T, Y, hT, hY, A, ha, hstep⟩ := step hz htop
    refine ⟨Option T, Y, inferInstance, hY, addFull A, free_addFull ha,
      ⟨none, fun _ => trivial⟩, ?_⟩
    intro W _ _ f D h hd
    obtain ⟨u, hu, hfull⟩ := h none
    have hA : Realizes D f A := fun t => h (some t)
    obtain ⟨E, he, hu', hext, hvc⟩ := orient hA hd hu fun y => (hfull y).mpr trivial
    obtain ⟨i, g, hg⟩ := hstep f E he (grow_of_extremal hext hu')
    obtain ⟨t, ht, _⟩ := hg r₀
    exact (Nat.succ_le_succ (lower g _ hg (extremal_edges hext i))).trans
      ((vcDim_edges_lt ⟨t, ht⟩).trans_le hvc)

end TruthMines.Results.ExtremalEmbedding
