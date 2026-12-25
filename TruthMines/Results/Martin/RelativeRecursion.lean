module

public import TruthMines.Results.Martin.Collect
public import Mathlib.Computability.TuringDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Elementary closure rules for Mathlib oracle computations -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability
namespace TruthMines.Results.Martin


def pack {δ : Type} [Primcodable δ] (z : δ) := Encodable.encode z

theorem pack_pr {δ : Type} [Primcodable δ] : Primrec (@pack δ _) := Primrec.encode

/-- An oracle for the successive letters in a fixed alphabet of size eight. -/
def digits (x : X) (n : ℕ) := pack (col x n)

def oracle (x : X) : ℕ →. ℕ := fun n => Part.some (digits x n)

def Rel (O : Set (ℕ →. ℕ)) (f : ℕ → ℕ) : Prop :=
  Nat.RecursiveIn O (fun n => Part.some (f n))

variable {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}

theorem Rel.of_pr (h : Primrec f) : Rel O f :=
  (Primrec.nat_iff.mp h).recursiveIn

theorem Rel.comp (hf : Rel O f) (hg : Rel O g) : Rel O (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq (fun _ => by simp)

theorem Rel.pair (hf : Rel O f) (hg : Rel O g) :
    Rel O (fun n => Nat.pair (f n) (g n)) :=
  (Nat.RecursiveIn.pair hf hg).of_eq (fun _ => by simp [seq_eq_bind_map])

theorem Rel.iterate (h : Rel O f) (d : ℕ) :
    Rel O (fun n => n.rec d (fun i r => f (Nat.pair i r))) := by
  let step (u : ℕ) := f (Nat.unpair u).2
  have hs : Rel O step := h.comp (Rel.of_pr (Primrec.snd.comp Primrec.unpair))
  have hr := Nat.RecursiveIn.prec (O:=O) (Rel.of_pr (Primrec.const d)) hs
  have hp : Rel O (fun n => Nat.pair 0 n) :=
    Rel.of_pr (Primrec₂.natPair.comp (Primrec.const _) Primrec.id)
  refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hr hp) ?_
  intro n
  simp only [Part.bind_eq_bind,Part.bind_some,Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := congrArg (fun p : Part ℕ => p.bind fun i =>
      Part.some (step (Nat.pair 0 (Nat.pair n i)))) ih
    simp only [Part.bind_some,step,Nat.unpair_pair] at hh
    simp only [step,Nat.unpair_pair]
    exact hh

theorem Rel.search (h : Rel O f) (hex : ∀ i, ∃ n, f (Nat.pair i n) = 0) :
    ∃ t, Rel O t ∧ ∀ i, f (Nat.pair i (t i)) = 0 := by
  let t (i : ℕ) := Nat.find (hex i)
  refine ⟨t,?_,fun i => Nat.find_spec (hex i)⟩
  apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.rfind h)
  intro i
  apply Nat.mem_rfind.mpr
  constructor
  · simp [t,Nat.find_spec (hex i)]
  · intro j hj
    have hn : f (Nat.pair i j) ≠ 0 := Nat.find_min (hex i) hj
    simp [hn]

end TruthMines.Results.Martin
