module

public import TruthMines.Results.Martin.Tapes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Turing reduction in the finite approximation presentation -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


/-!
A program is a primitive recursive transformation of finite strings. On a
particular oracle x it must only emit genuine prefixes of y, and the number
of symbols it emits must tend to infinity. No totality on other *infinite*
oracles is required. This is the usual Turing reducibility on infinite
strings. For the oracle machine interpretation, on length n simulate n steps
on the first n queries using only available symbols and keep the longest
initial segment answered. Conversely search through the finite prefixes
until enough output appears. In particular a time bound uniform in x is
not part of the definition.
-/

structure Valid (p : Tape → Tape) (x y : X) : Prop where
  sound : ∀ n, p (read x n) = read y (p (read x n)).length
  grows : Tendsto (fun n => (p (read x n)).length) atTop atTop

def Below (y x : X) := ∃ p : Program, Valid p.val x y
def SameDegree (x y : X) := Below x y ∧ Below y x

variable {x y z : X} {p q : Tape → Tape}

theorem Valid.unique (h : Valid p x y) (k : Valid p x z) : y = z := by
  apply reads_trunc.sep
  intro n
  obtain ⟨m,hm⟩ := (h.grows.eventually (eventually_ge_atTop n)).exists
  exact reads_trunc.mono hm (read_eq.mp ((h.sound m).symm.trans (k.sound m)))

theorem Valid.comp (h : Valid p y z) (k : Valid q x y) : Valid (p ∘ q) x z := by
  constructor
  · intro n
    simp only [Function.comp_apply]
    have he := h.sound (q (read x n)).length
    rwa [← k.sound n] at he
  · have hh := h.grows.comp k.grows
    simp only [Function.comp_def,← k.sound] at hh
    exact hh

theorem Valid.id (x : X) : Valid _root_.id x x :=
  ⟨fun n => by simp,by simp only [id_eq,read_length]; exact tendsto_id⟩

@[refl] theorem Below.refl (x : X) : Below x x := ⟨⟨id,Primrec.id⟩,Valid.id x⟩

theorem Below.trans (h : Below z y) (k : Below y x) : Below z x := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨⟨p.val ∘ q.val,p.property.comp q.property⟩,hp.comp hq⟩

theorem same_equivalence : Equivalence SameDegree :=
  ⟨fun x => ⟨Below.refl x,Below.refl x⟩,fun h => h.symm,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

theorem SameDegree.symm (h : SameDegree x y) : SameDegree y x := ⟨h.2,h.1⟩
theorem SameDegree.trans (h : SameDegree x y) (k : SameDegree y z) : SameDegree x z :=
  same_equivalence.trans h k

variable {A : Type} [MeasurableSpace A] {f g : A → X}

theorem measurable_valid (p : Tape → Tape) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | Valid p (f a) (g a)} := by
  let L (n : ℕ) (a : A) := (p (read (f a) n)).length
  have hp (n : ℕ) : Measurable (fun a => p (read (f a) n)) :=
    (measurable_of_countable p).comp ((measurable_read n).comp hf)
  have hl (n : ℕ) : Measurable (L n) :=
    (measurable_of_countable List.length).comp (hp n)
  have he : {a | Valid p (f a) (g a)} =
      (⋂ n, ⋂ m, {a | L n a = m → p (read (f a) n) = read (g a) m}) ∩
      (⋂ m, ⋃ N, ⋂ n ≥ N, {a | m ≤ L n a}) := by
    ext a
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion,forall_eq']
    exact ⟨fun h => ⟨h.sound,fun m => eventually_atTop.mp
      (h.grows.eventually (eventually_ge_atTop m))⟩,fun h =>
      ⟨h.1,tendsto_atTop.2 fun m => eventually_atTop.mpr (h.2 m)⟩⟩
  rw [he]
  refine MeasurableSet.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
    (measurableSet_eq_fun (hl n) measurable_const).imp (measurableSet_eq_fun (hp n)
      ((measurable_read m).comp hg))) ?_
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hl n)

theorem measurable_below (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | Below (f a) (g a)} := by
  simp only [Below,ofPred_exists]
  exact MeasurableSet.iUnion fun p => measurable_valid p.val hg hf

theorem measurable_degree (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | SameDegree (f a) (g a)} :=
  (measurable_below hf hg).inter (measurable_below hg hf)

theorem index_of_below (hf : Measurable f) (hg : Measurable g) (h : ∀ x, Below (g x) (f x)) :
    ∃ c : A → ℕ, Measurable c ∧ ∃ P : ℕ → Program, ∀ x, Valid (P (c x)).val (f x) (g x) := by
  obtain ⟨P,hP⟩ := exists_surjective_nat Program
  have he (x : A) : ∃ n, Valid (P n).val (f x) (g x) := by
    obtain ⟨p,hp⟩ := h x
    obtain ⟨n,rfl⟩ := hP p
    exact ⟨n,hp⟩
  exact ⟨fun x => Nat.find (he x),measurable_find he (fun n => measurable_valid _ hf hg),
    P,fun x => Nat.find_spec (he x)⟩

end TruthMines.Results.Martin
