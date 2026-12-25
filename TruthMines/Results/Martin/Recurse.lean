module

public import TruthMines.Results.Martin.Minimize
public import TruthMines.Results.Martin.ReadOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Simulation of relative primitive recursion and equivalence of the two presentations -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability
namespace TruthMines.Results.Martin


def simulateRec (p q : Tape → ℕ → Option ℕ) (w : Tape) (a n : ℕ) : Option ℕ :=
  n.rec (p w a) (fun j ih => ih.bind fun i => q w (Nat.pair a (Nat.pair j i)))

theorem simulateRec_pr {p q : Tape → ℕ → Option ℕ} (hp : Primrec₂ p) (hq : Primrec₂ q) :
    Primrec₂ (fun w z => simulateRec p q w (Nat.unpair z).1 (Nat.unpair z).2) := by
  let step (u : Tape × ℕ) (r : ℕ × Option ℕ) :=
    r.2.bind fun i => q u.1 (Nat.pair (Nat.unpair u.2).1 (Nat.pair r.1 i))
  have hs : Primrec₂ step := by
    apply Primrec₂.uncurry.mp
    refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
    apply Primrec₂.uncurry.mp
    exact hq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  exact (Primrec.nat_rec' (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
    (hp.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))) hs).to₂

variable {x y : X}

theorem Sim.prec {f g : ℕ →. ℕ} (hf : Sim x f) (hg : Sim x g) :
    Sim x (fun p =>
      let (a,n) := Nat.unpair p
      n.rec (f a) fun y ih => ih >>= fun i => g (Nat.pair a (Nat.pair y i))) := by
  obtain ⟨p,hp,ha⟩ := hf
  obtain ⟨q,hq,hb⟩ := hg
  refine ⟨_,simulateRec_pr hp hq,?_⟩
  intro z
  suffices ∀ a n : ℕ, Simulates (fun m => simulateRec p q (read x m) a n)
      (n.rec (f a) fun j ih => ih >>= fun i => g (Nat.pair a (Nat.pair j i))) from
    this (Nat.unpair z).1 (Nat.unpair z).2
  intro a n
  induction n with
  | zero => exact ha _
  | succ n ih =>
    exact ih.bind (b:=fun m i => q (read x m) (Nat.pair a (Nat.pair n i)))
      (v:=fun i => g (Nat.pair a (Nat.pair n i))) (fun _ => hb _)

theorem simulate {f : ℕ →. ℕ} (h : Nat.RecursiveIn {oracle x} f) : Sim x f := by
  induction h with
  | zero => exact Sim.pr (Primrec.const 0)
  | succ => exact Sim.pr Primrec.succ
  | left => exact Sim.pr (Primrec.fst.comp Primrec.unpair)
  | right => exact Sim.pr (Primrec.snd.comp Primrec.unpair)
  | oracle g hg =>
    rw [Set.mem_singleton_iff.mp hg]
    exact Sim.oracle x
  | pair _ _ ih ih' => exact ih.pair ih'
  | comp _ _ ih ih' => exact ih.comp ih'
  | prec _ _ ih ih' => exact ih.prec ih'
  | rfind _ ih => exact ih.rfind

theorem below_of_turing (h : oracle y ≤ᵀ oracle x) : Below y x := by
  obtain ⟨p,hp,ha⟩ := simulate (RecursiveIn.iff_nat.mp h)
  let f (w : Tape) (i : ℕ) := (p w i).map (unpack (0 : Letter))
  have hf : Primrec₂ f := (Primrec.option_map (hp.comp Primrec.fst Primrec.snd)
    ((unpack_pr _).comp₂ Primrec₂.right)).to₂
  apply below_of_columns hf
  intro i
  have he : unpack (0 : Letter) (digits y i) = col y i := unpack_encode _ _
  constructor
  · intro n
    cases hn : p (read x n) i with
    | none => exact Or.inl (by simp [f,hn])
    | some a =>
      have hh : a = digits y i := Part.mem_some_iff.mp ((ha i).sound n a hn)
      exact Or.inr (by simp [f,hn,hh,he])
  · filter_upwards [(ha i).complete (digits y i) (Part.mem_some_iff.mpr rfl)] with n hn
    simp [f,hn,he]

/-- Equivalence with Mathlib's Turing reducibility on the column oracles. -/
theorem below_iff_turing : Below y x ↔ oracle y ≤ᵀ oracle x :=
  ⟨Below.turing,below_of_turing⟩

theorem same_iff_turing : SameDegree y x ↔ oracle y ≡ᵀ oracle x :=
  and_congr below_iff_turing below_iff_turing

end TruthMines.Results.Martin
