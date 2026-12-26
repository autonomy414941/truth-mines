module

public import TruthMines.Results.CycleSeparation.Exchange
import Mathlib.Tactic.Ring

/-!
# Joining a central section to all its extensions

Each of the t exchanges adds two distinct letters on the varying
side. The whole row can then use a code on 2t+1 letters.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

namespace Strip

variable {G I : Type} [AddCommGroup G]
    (r : Strip) (p : Word G) (f : I → G)

def choices : Option (I × Bool) → Letter G
  | none => r.headLetter p
  | some (i,b) => r.endLetter p (f i) b

theorem choices_inj (nz : ∀ i, f i ≠ 0) (inj : Function.Injective f) :
    Function.Injective (r.choices p f) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) eq
  · rfl
  · have h := Option.some.inj eq
    exact (nz j (by simpa using (congrArg Prod.fst h).symm)).elim
  · have h := Option.some.inj eq
    exact (nz i (by simpa using congrArg Prod.fst h)).elim
  · have h := Option.some.inj eq
    have ne : (0 : V) ≠ unitV := by decide
    have ij := inj (add_left_cancel (congrArg Prod.fst h))
    have ab := pair_inj ne (spin_inj _ (congrArg Prod.snd h))
    rw [ij, ab]

def extended : Room G :=
  fun w => r.crossSection p (r.headLetter p) w ∨ ∃ i, r.patch p (f i) w

theorem extended_rate [Fintype I] (char : ∀ x : G, x+x = 0)
    (nz : ∀ i, f i ≠ 0) (inj : Function.Injective f)
    (dis : ∀ i j w, r.patch p (f i) w → r.patch p (f j) w → i = j)
    (avoid : ∀ i w, r.crossSection p (r.headLetter p) w → r.patch p (f i) w → False)
    {q : ℝ} (rate : Full (Option (I × Bool)) q) :
    Rate (r.extended p f) (q + Fintype.card I * 143) := by
  let R : Room G := fun w => ∃ i, r.balance p (f i) w
  have hr : Rate R (Fintype.card I * 143) := by
    simpa using mix_rates (fun i => r.balance p (f i)) R
      (fun i j w a b => dis i j w a.1 b.1) (fun i _ h => ⟨i,h⟩)
      (fun _ => 143) (fun i => r.balance_rate p _ (char _) (nz i))
  refine plus_rates (r.row_rate p _ (r.choices_inj p f nz inj) rate) hr ?_ ?_ ?_
  · rintro w ⟨(_|⟨i,a⟩),h⟩ ⟨j,hj,free⟩
    · exact avoid j w h hj
    · have h' : r.loan p (f i) w := ⟨a,h⟩
      have ij := dis i j w (r.loan_sub p _ (char _) h') hj
      exact free (ij ▸ h')
  · rintro w ⟨(_|⟨i,a⟩),h⟩
    · exact .inl h
    · exact .inr ⟨i,r.loan_sub p _ (char _) ⟨a,h⟩⟩
  · rintro w ⟨i,h,_⟩
    exact .inr ⟨i,h⟩

end Strip

end TruthMines.Results.CycleSeparation
