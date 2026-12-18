module

public import TruthMines.CycleLibrary.Cycle
public import Mathlib.Data.Nat.Prime.Basic

/-!
# A local lift of neighboring requests forces cycle divisibility
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Pattern := Pt → Tag

structure Admissible (S : Set ℕ) (u : Pattern) : Prop where
  good : ∀ i, (u i).Good S
  near : ∀ i j, (u i).Adj (u j)

def monochrome (p j : ℕ) : Pattern := fun _ => Tag.make p j

def crossing (p j : ℕ) : Pattern := fun r => if r = 0 then Tag.make p j else Tag.make p (j+1)

variable {S : Set ℕ} {p : ℕ}

theorem mono_ok (hp : 0 < p) (j : ℕ) : Admissible {p} (monochrome p j) :=
  ⟨fun _ => Tag.make_good rfl hp _,fun _ _ => .inl rfl⟩

theorem cross_ok (hp : 0 < p) (j : ℕ) : Admissible {p} (crossing p j) := by
  have a : (Tag.make p j).Adj (Tag.make p (j+1)) := .inr (.inl (Tag.make_up hp j))
  constructor
  · intro r; unfold crossing; split <;> exact Tag.make_good rfl hp _
  · intro r s; unfold crossing
    split_ifs <;> first | exact .inl rfl | exact a | exact a.rev

theorem closes {g : ℕ → Tag}
    (hg : ∀ i, (g i).Good S) (step : ∀ i, (g i).up = g (i+1))
    (endpt : g (3*p) = g 0) : (g 0).size ∣ p := by
  let q := (g 0).size
  have hh : (g 0).index < 3*q := (hg 0).2
  have e (i : ℕ) : g i = Tag.make q ((g 0).index + i) := by
    induction i with
    | zero => simp [Tag.make,Nat.mod_eq_of_lt hh,q]
    | succ i ih =>
      rw [←step,ih,Tag.make_up (by omega),←Nat.add_assoc]
  have tend : ((g 0).index + 3*p) % (3*q) = (g 0).index := congrArg Tag.index ((e _).symm.trans endpt)
  have he : (g 0).index + 3*p ≡ (g 0).index [MOD 3*q] :=
    tend.trans (Nat.mod_eq_of_lt hh).symm
  have hd : 3*q ∣ 3*p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel'
    (g 0).index (by simpa using he))
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd

/-- Each coordinate of the lift is determined by the request at that line. -/
structure Liftable (p : ℕ) (S : Set ℕ) where
  lift : ∀ u, Admissible {p} u → Pattern
  valid : ∀ u hu, Admissible S (lift u hu)
  colors : ∀ u hu r, (lift u hu r).color = (u r).color
  local_eq : ∀ u hu v hv r, u r = v r → lift u hu r = lift v hv r

theorem Liftable.mem (H : Liftable p S) (hp : p.Prime) (hs : ∀ j ∈ S, Nat.Prime j) :
    p ∈ S := by
  let g (i : ℕ) := H.lift _ (mono_ok hp.pos i) 0
  have good (i : ℕ) : (g i).Good S := (H.valid _ (mono_ok hp.pos i)).good 0
  have step (i : ℕ) : (g i).up = g (i+1) := by
    let h := cross_ok hp.pos i
    have e : g i = H.lift _ h 0 := H.local_eq _ _ _ _ _ (by simp [monochrome,crossing])
    have e' : g (i+1) = H.lift _ h 1 := by
      refine Eq.trans ?_ (H.local_eq _ (mono_ok hp.pos (i+1)) _ h 1 (by simp [monochrome,crossing]))
      have t := (Tag.get (good (i+1)) ((H.valid _ (mono_ok hp.pos (i+1))).good 1)
        ((H.valid _ (mono_ok hp.pos _)).near 0 1))
      simpa only [Tag.recover,g,H.colors,monochrome,ite_true] using t
    apply Tag.next_unique (good _) (good _) (by rw [e,e']; exact (H.valid _ _).near _ _)
    unfold g
    rw [H.colors,H.colors,monochrome,monochrome,← (Tag.make_good (S := {p}) rfl hp.pos i).color]
    exact congrArg Tag.color (Tag.make_up hp.pos i).symm
  have endpt : g (3*p) = g 0 := H.local_eq _ _ _ _ _ (by simp [monochrome,Tag.make])
  have hd := closes good step endpt
  have hq := (good 0).1
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · exact ((hs _ hq).ne_one he).elim
  · exact he ▸ hq

end TruthMines.CycleLibrary
