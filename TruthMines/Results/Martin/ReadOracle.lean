module

public import TruthMines.Results.Martin.RelativeRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Evaluating a finite-string program with a Mathlib oracle -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability
namespace TruthMines.Results.Martin




variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
  {O : Set (ℕ →. ℕ)} {f : ℕ → α} {g : ℕ → β}

def unpack (d : α) (n : ℕ) := (Encodable.decode (α:=α) n).getD d

theorem unpack_pr (d : α) : Primrec (unpack d) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const d)

@[simp] theorem unpack_encode (d a : α) : unpack d (pack a) = a := by simp [unpack,pack]

theorem Rel.run₂ (hf : Rel O (fun n => pack (f n))) (hg : Rel O (fun n => pack (g n)))
    (d : α) (e : β) {p : α → β → γ} (hp : Primrec₂ p) :
    Rel O (fun n => pack (p (f n) (g n))) := by
  have hh := Rel.comp (Rel.of_pr (pack_pr.comp
    (hp.comp ((unpack_pr d).comp (Primrec.fst.comp Primrec.unpair))
      ((unpack_pr e).comp (Primrec.snd.comp Primrec.unpair))))) (hf.pair hg)
  simpa only [Nat.unpair_pair,unpack_encode] using hh

theorem rel_read (x : X) : Rel {oracle x} (fun n => pack (read x n)) := by
  let step (q : ℕ) := pack (unpack ([] : Tape) (Nat.unpair q).2 ++
    [col x (Nat.unpair q).1])
  have hs : Rel {oracle x} step := by
    have hc : Rel {oracle x} (digits x) := Nat.RecursiveIn.oracle _ (mem_singleton _)
    have h₁ : Rel {oracle x} (fun n => pack (unpack ([] : Tape) (Nat.unpair n).2)) :=
      Rel.of_pr (pack_pr.comp ((unpack_pr ([] : Tape)).comp (Primrec.snd.comp Primrec.unpair)))
    have h₂ : Rel {oracle x} (fun n => pack (col x (Nat.unpair n).1)) :=
      hc.comp (Rel.of_pr (Primrec.fst.comp Primrec.unpair))
    exact Rel.run₂ h₁ h₂ [] 0 (p:=fun w a => w ++ [a])
      (Primrec.list_append.comp₂ Primrec₂.left
        (Primrec.list_cons.comp₂ Primrec₂.right (Primrec₂.const [])))
  have he (n : ℕ) : n.rec (pack ([] : Tape)) (fun i r => step (Nat.pair i r)) =
      pack (read x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hh := congrArg (fun r => step (Nat.pair n r)) ih
      refine hh.trans ?_
      simp [step,read,List.range_succ]
  simpa only [he] using hs.iterate (pack ([] : Tape))

theorem Below.turing {x y : X} (h : Below y x) : oracle y ≤ᵀ oracle x := by
  obtain ⟨p,hp⟩ := h
  let f (n : ℕ) := p.val (read x n)
  have hf : Rel {oracle x} (fun n => pack (f n)) := by
    have hh := Rel.comp (Rel.of_pr (pack_pr.comp (p.property.comp
      (unpack_pr ([] : Tape))))) (rel_read x)
    simpa only [unpack_encode] using hh
  let T (k : ℕ) (w : Tape) : ℕ := if k < w.length then 0 else 1
  have ht : Primrec₂ T :=
    (Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
      (Primrec.const 0) (Primrec.const 1)).to₂
  have hr : Rel {oracle x} (fun n => T (Nat.unpair n).1 (f (Nat.unpair n).2)) :=
    Rel.run₂ (f:=fun n => (Nat.unpair n).1) (g:=fun n => f (Nat.unpair n).2)
      (Rel.of_pr (Primrec.fst.comp Primrec.unpair))
      (hf.comp (Rel.of_pr (Primrec.snd.comp Primrec.unpair))) 0 [] ht
  have hex (k : ℕ) : ∃ n, T (Nat.unpair (Nat.pair k n)).1 (f (Nat.unpair (Nat.pair k n)).2) = 0 := by
    obtain ⟨n,hn⟩ := (hp.grows.eventually (eventually_gt_atTop k)).exists
    exact ⟨n,by simp [T,f,hn]⟩
  obtain ⟨t,ht,ht'⟩ := hr.search hex
  have hu : Rel {oracle x} (fun k => pack ((f (t k)).getD k 0)) :=
    Rel.run₂ (f:=fun k => f (t k)) (g:=id) (hf.comp ht) (Rel.of_pr Primrec.id)
      [] 0 (Primrec.list_getD 0)
  apply RecursiveIn.iff_nat.mpr
  refine Nat.RecursiveIn.of_eq hu ?_
  intro k
  have hlt : k < (f (t k)).length := by simpa [T] using ht' k
  have hw : f (t k) = read y (f (t k)).length := hp.sound _
  dsimp only
  rw [hw,read_getD y hlt]
  rfl

end TruthMines.Results.Martin
