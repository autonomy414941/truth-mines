module

public import TruthMines.Results.CycleSeparation.Rooms
public import TruthMines.Results.CycleSeparation.Regular

/-! # Transporting small packings across the three axes -/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

variable {X Y G : Type}

def act (e : D ≃ D) (f : D → X → Y) (w : Word X) : Word Y :=
  fun i => f (e.symm i) (w (e.symm i))

theorem act_inj {e : D ≃ D} {f : D → X → Y}
    (hf : ∀ i, Function.Injective (f i)) : Function.Injective (act e f) := by
  intro w z h
  funext i
  exact hf i (by simpa [act] using congrFun h (e i))

theorem Supply.transport {P : Region D X} {Q : Region D Y} {n : ℕ}
    (s : Supply P n) (e : D ≃ D) (f : D → X → Y) (hf : ∀ i, Function.Injective (f i))
    (sub : ∀ w, P w → Q (act e f w)) : Rate Q (n : ℝ) := by
  let b := fun j i a => f (e.symm i) (s.box j (e.symm i) a)
  have he (j : Fin n) (w : Word Bool) :
      point (b j) w = act e f (point (s.box j) (w ∘ e)) := by
    funext a
    simp [point, b, act]
  rw [← Fintype.card_fin n]
  refine repeated b (fun j w => ?_) ?_
  · rw [he]
    exact sub _ (s.fits _ _)
  · intro j k w z h
    rw [he, he] at h
    obtain ⟨eq,h⟩ := s.sep _ _ _ _ (act_inj hf h)
    exact ⟨eq,e.surjective.injective_comp_right h⟩

theorem place_inj (p : Word G) (a : D) : Function.Injective (place p a) := by
  rintro (_|x) (_|y) h <;> simp [place] at *
  exact h

theorem normal_rate (p : Word G) : Rate (small p) 80 := by
  obtain ⟨s⟩ := normalBoxes
  have h := s.transport (Q := small p) (Equiv.refl _) (place p) (place_inj p)
    (fun w hw => ⟨w,hw,rfl⟩)
  norm_num at h
  exact h

theorem pure_rate (p : Word G) : Rate (pureRoom p) 64 := by
  have he : Fintype.card (Fin 4 × Bool) = Fintype.card V := by rw [cardV]; simp
  let f := Fintype.equivOfCardEq he
  let I := Word (Fin 4)
  let b := fun (i : I) (a : D) (x : Bool) => some (p a, f (i a,x))
  have card : (Fintype.card I : ℝ) = 64 := by simp [I, Word, D]
  rw [← card]
  refine repeated b (fun i w => ⟨fun a => some (f (i a,w a)),fun _ => by simp,rfl⟩) ?_
  intro i j w z h
  have k (a) : (i a,w a) = (j a,z a) :=
    f.injective (congrArg Prod.snd (Option.some.inj (congrFun h a)))
  exact ⟨funext fun a => congrArg Prod.fst (k a),funext fun a => congrArg Prod.snd (k a)⟩

end TruthMines.Results.CycleSeparation
