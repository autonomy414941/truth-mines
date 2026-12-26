module

public import TruthMines.Results.TriangularPacking.Grid
public import TruthMines.Results.TriangularPacking.Tile12
public import TruthMines.Results.TriangularPacking.Tile35
public import TruthMines.Results.TriangularPacking.Tile73
public import TruthMines.Results.TriangularPacking.Tile139

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## Packing inside the groups

In a paired group use local numbers 0 to 7 for its ordinary
letters and 8 onwards for the shared letters. The six transferred
faces are kept free by the finite packing certificate.
-/

variable {t d : ℕ} {i j : Idx t}

private def tag (g : Fin t) (u : ℕ) : Idx t := some (g, decide (4 ≤ u))

private def inside (g : Fin t) (u : Fin (8 + (d+1))) : Letter t d :=
  if h : u.val < 8 then ordinary d (tag g u) ⟨u.val % 4, by omega⟩
  else .inr ⟨u.val - 8, by omega⟩

private theorem inside_inj (g : Fin t) : Function.Injective (inside (d := d) g) := by
  intro u v e
  apply Fin.ext
  unfold inside at e
  split at e <;> split at e <;> simp [ordinary, tag, Fin.ext_iff] at e <;> omega

private theorem inside_at {g : Fin t} {u : Fin (8 + (d+1))}
    (h : At i (inside g u)) : u.val < 8 ∧ i = tag g u := by
  obtain ⟨a, ha⟩ := h
  unfold inside at ha
  split at ha
  · exact ⟨by assumption, (Prod.mk.inj (Sum.inl.inj ha)).1.symm⟩
  · cases ha

private theorem avoids {g : Fin t} {u v w : Fin (8 + (d+1))}
    (h : free u v w = true) : ¬Wing i j (inside g u) (inside g v) (inside g w) := by
  rintro ⟨hne, hs, hv, hw⟩
  obtain ⟨hv, rfl⟩ := inside_at hv
  obtain ⟨hw, rfl⟩ := inside_at hw
  rw [Stripe, ite_eq_left (by rfl : grp (tag g v) = grp (tag g w))] at hs
  unfold inside at hs
  split at hs
  · simp [free] at h
    simp [ordinary, tag, Fin.ext_iff] at hs
    simp [tag] at hne
    omega
  · cases hs

private theorem inside_local (g : Fin t) (u v w : Fin (8 + (d+1))) (h : paired u v w) :
    Local (some g) (inside g u) (inside g v) (inside g w) := by
  have own : ∀ a : Fin (8 + (d+1)), Belongs (some g) (inside g a) := by
    intro a i hi
    rw [(inside_at hi).2]
    rfl
  have hit : ∀ a : Fin (8 + (d+1)), a.val < 8 → ∃ i, At i (inside g a) := by
    intro a ha
    rw [inside, dite_eq_left ha]
    exact ⟨_, at_ordinary ..⟩
  simp only [paired, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h, hx⟩, hy⟩, hz⟩ := h
  refine ⟨own u, own v, own w, ?_, fun _ _ => ⟨avoids hx, avoids hy, avoids hz⟩⟩
  rcases h with (h|h)|h
  · exact .inr (.inl (hit u h))
  · exact .inr (.inr (.inl (hit v h)))
  · exact .inr (.inr (.inr (hit w h)))

private def single (t : ℕ) (u : Fin (4 + (d+1))) : Letter t d :=
  if h : u.val < 4 then ordinary d none ⟨u.val, h⟩
  else .inr ⟨u.val - 4, by omega⟩

private theorem single_inj (t : ℕ) : Function.Injective (single (d := d) t) := by
  intro u v e
  apply Fin.ext
  unfold single at e
  split at e <;> split at e <;> simp [ordinary, Fin.ext_iff] at e <;> omega

private theorem single_local (u v w : Fin (4 + (d+1))) :
    Local none (single t u) (single t v) (single t w) := by
  have only : ∀ a : Fin (4 + (d+1)), ∀ i, At i (single t a) → i = none := by
    rintro a i ⟨b, hb⟩
    unfold single at hb
    split at hb
    · exact (Prod.mk.inj (Sum.inl.inj hb)).1.symm
    · cases hb
  have own : ∀ a : Fin (4 + (d+1)), Belongs none (single t a) :=
    fun a i hi => by rw [only a i hi]; rfl
  have avoid : ∀ i j (a b c : Fin (4 + (d+1))),
      ¬Wing i j (single t a) (single t b) (single t c) :=
    fun i j _ b c h =>
      h.1 ((only b i h.2.2.1).trans (only c j h.2.2.2).symm)
  exact ⟨own u, own v, own w, .inl rfl, fun i j =>
    ⟨avoid i j u v w, avoid i j v w u, avoid i j w u v⟩⟩

def localCount (d : ℕ) (g : GroupId t) : ℕ :=
  match g with
  | none => if d = 0 then 12 else 35
  | some _ => 73 + 33*d

theorem local_fits (hd : d = 0 ∨ d = 2) (g : GroupId t) :
    Fits (Local g : Region (Letter t d)) (localCount d g) := by
  cases g with
  | none =>
    have h : Fits (fun _ _ _ : Fin (4 + (d+1)) => True) (localCount d (none : GroupId t)) := by
      rcases hd with rfl|rfl
      · exact tile12.mono (fun _ _ _ _ => trivial)
      · exact tile35
    exact h.map (single_inj t) (single_inj t) (single_inj t)
      (fun a b c _ => single_local a b c)
  | some g =>
    have h : Fits (fun a b c : Fin (8 + (d+1)) => paired a b c = true)
        (localCount d (some g)) := by
      rcases hd with rfl|rfl
      · exact tile73
      · exact tile139
    exact h.map (inside_inj g) (inside_inj g) (inside_inj g) (inside_local g)

end TruthMines.Results.TriangularPacking
