module

public import TruthMines.Results.SyncTrace.Statement
public import TruthMines.Results.AverageTrace.Reconstruction

/-!
# Independent emissions with hidden block boundaries
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}

abbrev Emission := Sym → Experiment Bits

def meanLength (P : Experiment Bits) := P.E fun w => w.length
def second (P : Experiment Bits) := P.E fun w => (w.length:ℝ)^2

/-- Conditions uniform in the cutoff n. They allow taking longer
truncations of the same unbounded channel. -/
structure Regular (C : Emission) (H : ℝ) (n : ℕ) : Prop where
  large : 2 ≤ H
  common : ∀ (b : Sym) (F : ℕ → ℝ),
    (C b).E (fun w => F w.length) = (C 0).E (fun w => F w.length)
  finite : ∀ (b : Sym) (w : Bits), 0 < (C b).mass w → w.length ≤ n
  moment : ∀ b, second (C b) ≤ H
  lower : 1 ≤ H * meanLength (C 0)
  distinct : 1 ≤ H * |countMean (C 0) 1 - countMean (C 1) 1|

def reads (C : Emission) : Bits → Experiment Bits
  | [] => .point []
  | b::x => (C b).bind fun u => push (reads C x) (fun y => u++y)

variable {C : Emission}

lemma reads_cons (C : Emission) (b : Sym) (x : Bits) (f : Test) :
    (reads C (b::x)).E f = (C b).E fun u => (reads C x).E fun y => f (u++y) := rfl

lemma reads_snoc (C : Emission) (x : Bits) (b : Sym) (f : Test) :
    (reads C (x++[b])).E f = (reads C x).E fun y => (C b).E fun w => f (y++w) := by
  induction x generalizing f with
  | nil => simp [reads,eval_push,Experiment.bind_eval]
  | cons a x ih =>
    rw [List.cons_append,reads_cons,reads_cons]
    simp_rw [ih,List.append_assoc]

lemma Regular.length (hC : Regular C H n) (hy : 0 < (reads C x).mass y) :
    y.length ≤ x.length*n := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons a y => simp [reads,Experiment.mass] at hy
  | cons b x ih =>
    rw [reads] at hy
    obtain ⟨u,hu,hy⟩ := from_bind hy
    obtain ⟨v,hv,rfl⟩ := from_push hy
    rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih hv) (hC.finite b u hu)

lemma mean_upper (P : Experiment Bits) : meanLength P ≤ second P := by
  apply P.mono
  intro u
  exact_mod_cast (show u.length ≤ u.length^2 from Nat.le_self_pow (by decide) u.length)

lemma count_nonneg (P : Experiment Bits) (b : Sym) : 0 ≤ countMean P b :=
  P.nonneg fun _ => Nat.cast_nonneg _

lemma count_le (P : Experiment Bits) (b : Sym) : countMean P b ≤ meanLength P :=
  P.mono fun _ => Nat.cast_le.mpr List.count_le_length

lemma count_add (P : Experiment Bits) : countMean P 0 + countMean P 1 = meanLength P := by
  rw [countMean,countMean,← P.add]
  apply congrArg P.E
  funext w
  rw [← Nat.cast_add]
  congr 1
  induction w with
  | nil => simp
  | cons b w ih =>
    fin_cases b <;> simp <;> omega

namespace Regular

variable (hC : Regular C H n)
include hC

lemma pos : 0 < H := by linarith [hC.large]

lemma mean_pos : 0 < meanLength (C 0) :=
  pos_of_mul_pos_right (by linarith [hC.lower] : 0 < H*meanLength (C 0)) hC.pos.le

lemma mean_eq (b : Sym) : meanLength (C b) = meanLength (C 0) :=
  hC.common b fun i => i

lemma mean_le (b : Sym) : meanLength (C b) ≤ H := (mean_upper _).trans (hC.moment b)

lemma counts (b u : Sym) : countMean (C b) u ≤ H := (count_le _ _).trans (hC.mean_le b)

end Regular

end

end TruthMines.Results.SyncTrace
