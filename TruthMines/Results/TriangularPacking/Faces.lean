module

public import TruthMines.Results.TriangularPacking.Latin
public import TruthMines.Results.TriangularPacking.Tile12
public import TruthMines.Results.TriangularPacking.Products

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularPacking

/-!
## Transferring a face

The packing of size 12 uses only ordinary points and three
individual faces. The fifth symbol on each axis can therefore
be chosen independently for every marked triple. When the two
other indices are paired we use a reserved plane in their group.
-/

variable {t d : ℕ} {i j k : Idx t} {x y z : Letter t d}

private def pairs : Fin 2 × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by simp)

theorem ordinary_fits (r : remote i j k) : Fits (Cell i j k : Region (Letter t d)) 8 := by
  have h := @bricks (Letter t d) (Cell i j k) _ _ _ _ _ _
    _ _ _ ((ordinary_inj i).comp pairs.injective)
    ((ordinary_inj j).comp pairs.injective) ((ordinary_inj k).comp pairs.injective)
    (fun _ _ _ => Or.inl ⟨r, at_ordinary .., at_ordinary .., at_ordinary ..⟩)
  simpa using h

/-- Only ordinary letters and the first common letter. -/
def Base (x : Letter t d) : Prop := (∃ i, At i x) ∨ x = .inr 0

def First (i j k : Idx t) (x y z : Letter t d) : Prop :=
  Cell i j k x y z ∧ Base x ∧ Base y ∧ Base z

private def send (d : ℕ) (i j k : Idx t) (u : Fin 5) : Letter t d :=
  if h : u.val < 4 then ordinary d i ⟨u.val, h⟩ else tip d j k

private theorem send_inj (hne : i ≠ j) (k : Idx t) :
    Function.Injective (send d i j k) := by
  intro u v e
  have dis : ∀ a, ordinary d i a ≠ tip d j k := by
    intro a ha
    have hs := stripe_tip (d := d) j k
    rw [← ha] at hs
    exact hne (hs.matching (at_ordinary ..)).1
  apply Fin.ext
  unfold send at e
  split at e <;> split at e
  · exact congrArg (@Fin.val 4) (ordinary_inj i e)
  · exact (dis _ e).elim
  · exact (dis _ e.symm).elim
  · omega

private theorem send_base (i j k : Idx t) (u : Fin 5) : Base (send d i j k u) := by
  unfold send
  split
  · exact .inl ⟨i, at_ordinary ..⟩
  · unfold tip
    split
    · exact .inl ⟨j, at_ordinary ..⟩
    · exact .inr rfl

theorem first_fits (r : remote i j k) (hm : Mark i j k) :
    Fits (First i j k : Region (Letter t d)) 12 := by
  obtain ⟨hij, hjk, hki⟩ := hm.distinct r
  apply tile12.map (send_inj hij k) (send_inj hjk i) (send_inj hki j)
  intro u v w h
  refine ⟨?_, send_base .., send_base .., send_base ..⟩
  simp only [face5, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Fin.lt_def] at h
  change ((u.val < 4 ∨ v.val < 4) ∧ (v.val < 4 ∨ w.val < 4)) ∧
    (w.val < 4 ∨ u.val < 4) at h
  unfold send
  split <;> split <;> split
  · exact .inl ⟨r, at_ordinary .., at_ordinary .., at_ordinary ..⟩
  · exact .inr ⟨hm, .inr (.inr ⟨hij, stripe_tip .., at_ordinary .., at_ordinary ..⟩)⟩
  · exact .inr ⟨hm, .inr (.inl ⟨hki, stripe_tip .., at_ordinary .., at_ordinary ..⟩)⟩
  · omega
  · exact .inr ⟨hm, .inl ⟨hjk, stripe_tip .., at_ordinary .., at_ordinary ..⟩⟩
  all_goals omega

/-- The extra layers have even thickness. They are used only
between different groups. -/
def Extra (i j : Idx t) (x y z : Letter t d) := Wing i j x y z ∧ ¬ Base x

def bonus (d : ℕ) (i j : Idx t) : ℕ := if grp i = grp j then 0 else 2*d

theorem extra_fits (hd : d = 0 ∨ d = 2) (i j : Idx t) :
    Fits (Extra i j : Region (Letter t d)) (bonus d i j) := by
  unfold bonus
  split
  · apply Fits.zero
  next h =>
    rcases hd with rfl|rfl
    · apply Fits.zero
    let e : Fin 1 × Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
    let f : Fin 1 × Bool → Letter t 2 := fun p => .inr (e p).succ
    have hf : Function.Injective f :=
      fun _ _ h => e.injective (Fin.succ_injective _ (Sum.inr.inj h))
    have pack := @bricks (Letter t 2) (Extra i j) _ _ _ _ _ _ _ _ _
      hf ((ordinary_inj i).comp pairs.injective) ((ordinary_inj j).comp pairs.injective)
      (by
        intro u v w
        refine ⟨⟨fun q => h (q ▸ rfl), ?_, at_ordinary .., at_ordinary ..⟩, ?_⟩
        · exact (show Stripe i j (f u) from by
            rw [Stripe, ite_eq_right h]
            exact ⟨_, rfl⟩)
        · rintro (⟨a, ha⟩|ha)
          · exact ha.not_shared _ rfl
          · exact Fin.succ_ne_zero _ (Sum.inr.inj ha))
    simpa using pack

theorem marked_fits (hd : d = 0 ∨ d = 2) (r : remote i j k) (hm : Mark i j k) :
    Fits (Cell i j k : Region (Letter t d)) (12 + bonus d j k + bonus d k i + bonus d i j) := by
  have f₁ := (first_fits (d := d) r hm).union (extra_fits hd j k)
    (fun _ _ _ p q => q.2 p.2.1)
  have f₂ := f₁.union (extra_fits hd k i).rotate (by
    rintro x y z (p|p) q
    · exact q.2 p.2.2.1
    · exact p.1.skew q.1)
  refine f₂.combine (extra_fits hd i j).rotate.rotate ?_ ?_ ?_
  · rintro x y z ((p|p)|p) q
    · exact q.2 p.2.2.2
    · exact q.1.skew p.1
    · exact p.1.skew q.1
  · rintro x y z ((p|p)|p)
    · exact p.1
    · exact .inr ⟨hm, .inl p.1⟩
    · exact .inr ⟨hm, .inr (.inl p.1)⟩
  · exact fun _ _ _ p => .inr ⟨hm, .inr (.inr p.1)⟩

end TruthMines.Results.TriangularPacking
