module

public import TruthMines.Results.PowerMoment.Columns

/-! # Independent pairs or independent singletons over an enlarged fixed base -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j m d : ℕ} {β : Type} {E : Type} [Field E] [CharZero E]

structure Frame (d : ℕ) (b : β → E) (x : Fin m → J → E) (a : J → E) : Prop where
  dim : d = 1 ∨ d = 2
  free : Free (columns d b x)
  anchor : ∀ k, D ℚ E (a k) ∈ space b
  fresh : d = 1 → ∀ i k, D ℚ E (x i k) ∉ space b
  dep : d = 1 → ∀ i, D ℚ E (x i 1) ∈ space (extend b (x i 0))

variable {r : Run ℓ K j}

abbrev Entry (r : Run ℓ K j) := Sample r × J

def entry (p : Entry r) := p.1.val p.2

private lemma singletons [Fintype β] {b : β → L} (hb : Free b) (r : Run ℓ K j) (m : ℕ) :
    ∃ x : Fin m → Sample r, Free (columns 1 b (Sample.val ∘ x)) ∧
      ∀ i k, D ℚ L ((x i).val k) ∉ space b := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, hb.empty _ _,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x,hx,hf⟩ := ih
    let c := columns 1 b (Sample.val ∘ x)
    obtain ⟨y,hy⟩ := r.escape (Set.finite_range c)
    have hne (k) : D ℚ L (y.val k) ∉ space c := by
      rw [space,mem_dSpan,IntermediateField.mem_acl]
      exact hy k
    have hn := Free.cons (Free.add_one (y := y.val) (free_extend.mpr ⟨hx,hne 0⟩))
    refine ⟨Fin.cons y x,?_,?_⟩
    · have he : Sample.val ∘ Fin.cons y x = Fin.cons y.val (Sample.val ∘ x) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [he]
      exact hn
    · intro i k
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        have hh : space b ≤ space c := space_le.mpr fun t => in_space c (.inl t)
        exact fun e => hne k (hh e)
      | succ i => simpa using hf i k

def Chosen (r : Run ℓ K j) :=
  ∃ (β : Type) (_ : Fintype β) (m d : ℕ) (b : β → Entry r) (x : Fin m → Sample r)
      (a : Sample r), K*(Fintype.card β + 1)+3 ≤ m ∧
    Frame d (entry ∘ b) (Sample.val ∘ x) a.val

private lemma curves [Fintype β] (b : β → Entry r) (a : Sample r)
    (hb : Free (entry ∘ b)) (ha : ∀ k, D ℚ L (a.val k) ∈ space (entry ∘ b))
    (h : ∀ y : Sample r, ¬ Free (extend (extend (entry ∘ b) (y.val 0)) (y.val 1))) :
    Chosen r := by
  let m := K*(Fintype.card β + 1)+3
  obtain ⟨x,hx,hf⟩ := singletons hb r m
  refine ⟨β,inferInstance,m,1,b,x,a,le_rfl,.inl rfl,hx,ha,fun _ => hf,fun _ i => ?_⟩
  by_contra hn
  exact h (x i) (free_extend.mpr ⟨free_extend.mpr ⟨hb,hf i 0⟩,hn⟩)

private lemma pairs [Fintype β] (b : β → Entry r) (a : Sample r)
    (hb : Free (entry ∘ b)) (ha : ∀ k, D ℚ L (a.val k) ∈ space (entry ∘ b)) :
    Chosen r := by
  by_contra h
  have aux (m : ℕ) :
      ∃ x : Fin m → Sample r, Free (columns 2 (entry ∘ b) (Sample.val ∘ x)) := by
    induction m with
    | zero => exact ⟨Fin.elim0,hb.empty _ _⟩
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih
      let c : Idx β m 2 → Entry r := Sum.elim b fun t => (x t.1,fstCoord t.2)
      have hc : entry ∘ c = columns 2 (entry ∘ b) (Sample.val ∘ x) := by
        funext t
        cases t <;> rfl
      have hh : space (entry ∘ b) ≤ space (entry ∘ c) :=
        space_le.mpr fun t => in_space (entry ∘ c) (.inl t)
      have hd := mt (curves c a (by rw [hc]; exact hx) (fun k => hh (ha k))) h
      push Not at hd
      obtain ⟨y,hy⟩ := hd
      rw [hc] at hy
      refine ⟨Fin.cons y x,?_⟩
      have he : Sample.val ∘ Fin.cons y x = Fin.cons y.val (Sample.val ∘ x) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [he]
      exact Free.cons (Free.add_two hy)
  obtain ⟨x,hx⟩ := aux (K*(Fintype.card β + 1)+3)
  exact h ⟨β,inferInstance,_,2,b,x,a,le_rfl,.inr rfl,hx,ha,by simp,by simp⟩

theorem Run.choose (r : Run ℓ K j) : Chosen r := by
  obtain ⟨a,_⟩ := r.fresh 0
  obtain ⟨β,i,hi,he,hb⟩ := exists_linearIndependent' L (D ℚ L ∘ a.val)
  let : Fintype β := Fintype.ofInjective i hi
  refine pairs (fun t => (a,i t)) a hb (fun k => ?_)
  change D ℚ L (a.val k) ∈ space (a.val ∘ i)
  rw [space,dSpan_range,← Function.comp_assoc,he]
  exact Submodule.subset_span (Set.mem_range_self k)

end PowerMoment
