module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Bounds

/-!
# Compiling a parallel batch of ordered product requests on the existing DAG

A batch is a list of output requests, not a second circuit datatype. Its
realization appends exactly one ordinary multiplication gate for each product;
a pass-through returns the original wire. Ordered words and earliest arrival
times are preserved in the same statement, including outputs of earlier gates.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

structure Ext (D : CircuitDag K V m) (w t : ℕ) extends Expansion D w t where
  ordered : ∀ x, word dag (lift x) = word D x
  products : ProductOnly D → ProductOnly dag

noncomputable def Ext.ident (D : CircuitDag K V m) : Ext D 0 0 where
  toExpansion := Expansion.ident D
  ordered _ := rfl
  products := id

noncomputable def Ext.follow {w t s u : ℕ} (E : Ext D w t) (F : Ext E.dag s u) :
    Ext D (w+s) (max t u) where
  toExpansion := E.toExpansion.follow F.toExpansion
  ordered x := (F.ordered _).trans (E.ordered x)
  products h := F.products (E.products h)

noncomputable def Ext.relax {w t s u : ℕ} (E : Ext D w t) (hw : w≤s) (ht : t≤u) :
    Ext D s u where
  toExpansion := E.toExpansion.relax hw ht
  ordered := E.ordered
  products := E.products

/-- The formal word and absolute physical availability of a real wire. -/
def info (D : CircuitDag K V m) (w : LiveWire D) : List V × ℕ :=
  (word D w.val,arrival D w.val)

def combineInfo (a b : List V × ℕ) : List V × ℕ := (a.1++b.1,max a.2 b.2+1)

@[simp] theorem keep_info {w t : ℕ} (E : Ext D w t) (x : LiveWire D) :
    info E.dag (E.keep x) = info D x := Prod.ext (E.ordered _) (E.liftTime _)

/-- One output request on already existing wires, with no nested gates. -/
inductive Request (R : Type*)
  | pass (x : R)
  | prod (x y : R)

def Request.map {R S : Type*} (f : R → S) : Request R → Request S
  | .pass x => .pass (f x) | .prod x y => .prod (f x) (f y)

def Request.cost {R : Type*} : Request R → ℕ
  | .pass _ => 0 | .prod _ _ => 1

def Request.read {R A : Type*} (f : R → A) (op : A → A → A) : Request R → A
  | .pass x => f x | .prod x y => op (f x) (f y)

@[simp] theorem Request.cost_map {R S : Type*} (f : R → S) (q : Request R) :
    (q.map f).cost = q.cost := by cases q <;> rfl

@[simp] theorem Request.read_map {R S A : Type*} (f : R → S) (g : S → A)
    (op : A → A → A) (q : Request R) : (q.map f).read g op=q.read (g ∘ f) op := by
  cases q <;> rfl

private theorem step (q : Request (LiveWire D)) :
    ∃ E : Ext D q.cost (q.read (info D) combineInfo).2,
      ∃ out : LiveWire E.dag, info E.dag out=q.read (info D) combineInfo := by
  cases q with
  | pass x => exact ⟨(Ext.ident D).relax le_rfl (Nat.zero_le _),x,rfl⟩
  | prod x y =>
    let B := Builder.append D .mul (by decide) x y
    let E : Ext D 1 (max (arrival D x.val) (arrival D y.val)+1) :=
      { toExpansion := { B with cost := le_rfl, span := le_rfl },
        ordered := fun w => word_weaken D .mul x.val y.val w,
        products := fun h => ⟨h,rfl⟩ }
    let out : LiveWire E.dag := ⟨.inr (.inr (Fin.last m)),trivial⟩
    exact ⟨E,out,Prod.ext (word_last D .mul _ _) (arrival_last D .mul _ _)⟩

private theorem batchAt (N : ℕ) : ∀ {m} (D : CircuitDag K V m)
    (qs : List (Request (LiveWire D))) (T : ℕ), qs.length=N →
    (∀ q∈qs, (q.read (info D) combineInfo).2 ≤ T) →
    ∃ E : Ext D ((qs.map Request.cost).sum) T,
      ∃ out : List (LiveWire E.dag),
        out.map (info E.dag) = qs.map (Request.read (info D) combineInfo) := by
  induction N with
  | zero =>
    intro m D qs T hl _
    have he : qs=[] := List.length_eq_zero_iff.mp hl
    subst qs; exact ⟨(Ext.ident D).relax le_rfl (Nat.zero_le _),[],rfl⟩
  | succ N ih =>
    intro m D qs T hl hq
    cases qs with
    | nil => simp at hl
    | cons q qs =>
      obtain ⟨F,x,hx⟩ := step q
      let qs' := qs.map (Request.map F.keep)
      have readEq (v : Request (LiveWire D)) :
          (v.map F.keep).read (info F.dag) combineInfo = v.read (info D) combineInfo := by
        cases v <;> simp [Request.map,Request.read]
      have hq' : ∀ v∈qs', (v.read (info F.dag) combineInfo).2 ≤ T := by
        intro v hmem
        obtain ⟨u,hu,he⟩ := List.mem_map.mp (show v∈qs.map (Request.map F.keep) from hmem)
        subst v
        exact (congrArg Prod.snd (readEq u)).le.trans (hq u (List.mem_cons_of_mem _ hu))
      have hlen : qs'.length=N := by simpa [qs'] using Nat.succ.inj hl
      obtain ⟨G,ys,hy⟩ := ih F.dag qs' T hlen hq'
      have hwork : (qs'.map Request.cost).sum=(qs.map Request.cost).sum := by
        simp [qs',List.map_map,Function.comp_def]
      have ht := hq q (List.mem_cons_self ..)
      let E := (F.follow G).relax (s:=((q::qs).map Request.cost).sum) (by simp [hwork]) (max_le ht le_rfl)
      refine ⟨E,(G.keep x)::ys,?_⟩
      change info G.dag (G.keep x) :: ys.map (info G.dag) = _
      rw [keep_info,hx,hy]
      simp [qs',List.map_map,Function.comp_def,readEq]

/-- All outputs in one shared physical array. A later entry in the batch
never waits for an unrelated earlier entry solely because of its position
in the list of gate declarations. -/
theorem batch (qs : List (Request (LiveWire D))) (T : ℕ)
    (hq : ∀ q∈qs, (q.read (info D) combineInfo).2 ≤ T) :
    ∃ E : Ext D ((qs.map Request.cost).sum) T,
      ∃ out : List (LiveWire E.dag),
        out.map (info E.dag) = qs.map (Request.read (info D) combineInfo) :=
  batchAt qs.length D qs T rfl hq

end TruthMines.Core.Complexity.DivisionFree.Prefix
