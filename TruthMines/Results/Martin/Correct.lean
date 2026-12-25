module

public import TruthMines.Results.Martin.Columns
public import TruthMines.Results.Martin.Signal
public import TruthMines.Results.Martin.Decoder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Every safe comparison computes the entire signal -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


variable {k : ℕ} {U : Set X} {D : X → X} {P : Path k → Program}

structure Prepared (D : X → X) (U : Set X) (P : Path k → Program) : Prop where
  start : ∀ x, D x none 0 = x none 0
  next : ∀ x ∉ U, ∀ s, Valid (P s).val (D x) (D (child k s x))

variable {x y : X} {u : Stream}

theorem firstBit_eq (h : Prepared D U P) (hs : Signal x y u) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : firstBit (read (D x) i,read (D y) j) = some (u 0) := by
  simp only [firstBit,read_length,hi.ne',hj.ne',ite_false,read_getD _ hi,read_getD _ hj]
  exact congrArg some ((congrArg₂ (· + ·) (h.start x) (h.start y)).trans hs.first)

theorem Prepared.correct (h : Prepared D U P) (hs : Signal x y u)
    (hx : x ∈ safe k U) (hy : y ∈ safe k U) {a b : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) (d : ℕ) :
    Produces (fun n => decode P d (read (D x) (a n),read (D y) (b n))) (u d) := by
  induction d generalizing x y u a b with
  | zero =>
    simp only [decode]
    constructor
    · intro n
      by_cases hi : a n = 0
      · simp [firstBit,hi]
      by_cases hj : b n = 0
      · simp [firstBit,hj]
      exact Or.inr (firstBit_eq h hs (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj))
    · filter_upwards [ha.eventually (eventually_gt_atTop 0),
        hb.eventually (eventually_gt_atTop 0)] with n hi hj
      exact firstBit_eq h hs hi hj
  | succ d ih =>
    let z (n : ℕ) := (read (D x) (a n),read (D y) (b n))
    let v (n : ℕ) (s : Path k) := decode P d (advance (P s) (z n))
    let good (s : Path k) := child k s x ∈ safe k U ∧ child k s y ∈ safe k U
    have hc (s : Path k) (hg : good s) : Produces (fun n => v n s) (u (d+1)) := by
      have hp := h.next _ (safe_start hx) s
      have hq := h.next _ (safe_start hy) s
      have ht := ih (hs.child s) hg.1 hg.2 (hp.grows.comp ha) (hq.grows.comp hb)
      simp only [Function.comp_apply,← hp.sound,← hq.sound] at ht
      exact ht
    have hf : few good := few_children hx hy
    change Produces (fun n => vote (v n)) (u (d+1))
    constructor
    · exact fun n => hf.sound fun s hg => (hc s hg).1 n
    · have he : ∀ᶠ n in atTop, ∀ s, good s → v n s = some (u (d+1)) := by
        apply eventually_all.mpr
        intro s
        by_cases hg : good s
        · exact (hc s hg).2.mono fun _ hn _ => hn
        · exact Eventually.of_forall fun _ h => False.elim (hg h)
      exact he.mono fun n hn => hf.complete hn

def repeatRow (u : Stream) : X := fun _ => u

theorem Prepared.recovers (h : Prepared D U P) (hs : Signal x y u)
    (hx : x ∈ safe k U) (hy : y ∈ safe k U) {w : X}
    (hxw : Below (D x) w) (hyw : Below (D y) w) : Below (repeatRow u) w := by
  obtain ⟨p,hp⟩ := hxw
  obtain ⟨q,hq⟩ := hyw
  let emit (b : Option Bit) : Option Letter := b.map fun a _ => a
  let f (z : Tape) (i : ℕ) := emit (decode P i (p.val z,q.val z))
  have hf : Primrec₂ f := ((finite_pr emit).comp
    ((decode_pr P).comp Primrec.snd ((p.property.pair q.property).comp Primrec.fst))).to₂
  apply below_of_columns hf
  intro i
  have hc := h.correct hs hx hy hp.grows hq.grows i
  simp only [← hp.sound,← hq.sound] at hc
  constructor
  · intro n
    rcases hc.1 n with he|he
    · exact Or.inl (congrArg emit he)
    · exact Or.inr (congrArg emit he)
  · exact hc.2.mono fun n hn => congrArg emit hn

theorem from_rows {x w : X} (h : ∀ i, Below (repeatRow (x i)) w) : Below x w := by
  let y (i : Row) := if i = none then x none else x (some false)
  have hy : Below y w := (h none).combine (h (some false))
    (fun a b i => if i = none then a i else b i)
    (fun k => by funext i; by_cases hi : i = none <;> simp [col,y,hi,repeatRow])
  exact hy.combine (h (some true)) (fun a b i => if i = (some true) then b i else a i)
    (fun k => by funext i; rcases i with _|(_|_) <;> rfl)

end TruthMines.Results.Martin
