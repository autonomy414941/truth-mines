module

public import TruthMines.Results.Martin.Tag
public import TruthMines.Results.Martin.Children
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # One finite lookup for each child, with an arbitrarily small error set -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


theorem measurable_factor {D : X → X} {A : Set X} (hd : Measurable D)
    (ha : MeasurableSet A) (hi : InjOn D A) {c : X → ℕ} (hc : Measurable c) :
    ∃ g : X → ℕ, Measurable g ∧ ∀ x ∈ A, g (D x) = c x := by
  let R (y : X) (k : ℕ) := y ∈ D '' (A ∩ c ⁻¹' {k}) ∨ y ∉ D '' A
  have hm (k : ℕ) : MeasurableSet {y | R y k} :=
    ((ha.inter (hc (measurableSet_singleton k))).image_of_measurable_injOn hd
      (hi.mono inter_subset_left)).union (ha.image_of_measurable_injOn hd hi).compl
  have he (y : X) : ∃ k, R y k := by
    by_cases h : y ∈ D '' A
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨c x,Or.inl ⟨x,⟨hx,rfl⟩,rfl⟩⟩
    · exact ⟨0,Or.inr h⟩
  refine ⟨_,measurable_find he hm,?_⟩
  intro x hx
  obtain ⟨z,⟨hz,hk⟩,he⟩ := (Nat.find_spec (he (D x))).resolve_right
    (not_not.mpr (mem_image_of_mem _ hx))
  obtain rfl := hi hz hx he
  exact Eq.symm hk

theorem finite_read (m : ℕ) : (range fun x => read x m).Finite := by
  let e (z : Block m) : X := fun r j => if h : j < m then z r ⟨j,h⟩ else 0
  have he (z : Block m) : trunc m (e z) = z := by ext; simp [e,trunc,cut]
  refine (finite_range (fun b => read (e b) m)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨trunc m x,read_eq.mpr (he _)⟩

def table (m : ℕ) (Q : Tape → Program) (w : Tape) :=
  if w.length < m then [] else
    if w.take m ∈ range (fun x => read x m) then (Q (w.take m)).val w else []

theorem table_pr (m : ℕ) (Q : Tape → Program) : Primrec (table m Q) :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.list_length (Primrec.const m)) (Primrec.const [])
    (finite_switch (Primrec.list_take.comp (Primrec.const m) Primrec.id) (finite_read m)
      (p:=fun b => (Q b).val) (fun b => (Q b).property) (Primrec.const []))

theorem table_valid {x y : X} {m : ℕ} {Q : Tape → Program}
    (h : Valid (Q (read x m)).val x y) : Valid (table m Q) x y := by
  have he (n : ℕ) (hn : m ≤ n) : table m Q (read x n) = (Q (read x m)).val (read x n) := by
    simp [table,not_lt.mpr hn,read_take x hn]
  constructor
  · intro n
    by_cases hn : m ≤ n
    · rw [he n hn]
      exact h.sound _
    · simp [table,lt_of_not_ge hn,read]
  · apply h.grows.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [he n hn]

theorem finite_lookup {D T : X → X} (hd : Measurable D) (ht : Measurable T)
    {A : Set X} (ha : MeasurableSet A) (hi : InjOn D A) (h : ∀ x, Below (T x) (D x))
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : Program, ∃ E : Set X, MeasurableSet E ∧ fair.real Eᶜ < ε ∧
      ∀ x ∈ A, x ∈ E → Valid P.val (D x) (T x) := by
  obtain ⟨c,hc,L,hL⟩ := index_of_below hd ht h
  obtain ⟨g,hg,hc'⟩ := measurable_factor hd ha hi hc
  obtain ⟨m,E,hm,hu,hs⟩ := (reads_trunc.lookup (fair.map D) hg he).exists
  have hx (b : Tape) : ∃ q : Program, ∀ z ∈ E, read z m = b → q = L (g z) := by
    by_cases ht : ∃ z ∈ E, read z m = b
    · obtain ⟨z,hz,rfl⟩ := ht
      exact ⟨L (g z),fun y hy he => congrArg L (hs _ hz _ hy (read_eq.mp he.symm))⟩
    · exact ⟨Classical.choice inferInstance,fun z hz h => False.elim (ht ⟨z,hz,h⟩)⟩
  choose Q hQ using hx
  refine ⟨⟨table m Q,table_pr m Q⟩,D ⁻¹' E,hd hm,?_,?_⟩
  · rwa [Measure.real,Measure.map_apply hd hm.compl,preimage_compl] at hu
  · intro x hx he
    apply table_valid
    rw [hQ _ _ he rfl,hc' x hx]
    exact hL x

theorem child_lookup {D : X → X} (hd : Measurable D) (k : ℕ) [NeZero k] {A : Set X}
    (ha : MeasurableSet A) (hi : InjOn D A)
    (h : ∀ s x, Below (D (child k s x)) (D x))
    {ε : ℝ} (he : 0 < ε) (hs : fair.real Aᶜ ≤ ε) :
    ∃ P : Path k → Program, ∃ U : Set X, MeasurableSet U ∧ fair.real U ≤ 2*ε ∧
      ∀ x ∉ U, ∀ s, Valid (P s).val (D x) (D (child k s x)) := by
  have hp : (0:ℝ) < Fintype.card (Path k) := by positivity
  choose P E hm hu hv using (fun s => finite_lookup hd
    (hd.comp (child_law k s).measurable) ha hi (h s) (div_pos he hp))
  refine ⟨P,Aᶜ ∪ ⋃ s, (E s)ᶜ,ha.compl.union (MeasurableSet.iUnion fun s => (hm s).compl),?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [two_mul]
    refine add_le_add hs ((measureReal_iUnion_fintype_le _).trans ?_)
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun s _ => (hu s).le)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  · intro x hx s
    exact hv s x (by_contra fun hn => hx (.inl hn))
      (by_contra fun hn => hx (.inr (mem_iUnion.mpr ⟨s,hn⟩)))

end TruthMines.Results.Martin
