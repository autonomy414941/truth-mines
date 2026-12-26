module

public import TruthMines.Results.BernoulliEndpoint.Representatives
public import TruthMines.Results.FiniteSums.Selection
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Retaining finitely many distinct sums in a finite group
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

open scoped DirectSum

variable {G ι : Type} [AddCommGroup G]

lemma reduce_fg [AddGroup.FG G] (s : Finset G) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (f : G →+ K), Set.InjOn f s := by
  obtain ⟨n,I,fi,p,hp,e,⟨a⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let L := ⨁ i : I, ZMod (p i ^ e i)
  let hne (i : I) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let ev (v : G × G × Fin n) :=
    ((a v.2.1).1 v.2.2 - (a v.1).1 v.2.2).natAbs
  obtain ⟨m,hm⟩ := exists_nat_subset_range ((s ×ˢ s ×ˢ univ).image ev)
  let f : G →+ ((Fin n → ZMod (m+1)) × L) :=
    { toFun := fun g ↦ (fun i ↦ ((a g).1 i : ZMod (m+1)), (a g).2)
      map_zero' := by simp; rfl
      map_add' := by
        intro x y
        ext i <;> simp; rfl }
  let hfi : Finite L := by
    unfold L
    exact Finite.of_injective (fun z i ↦ z i) DFunLike.coe_injective
  refine ⟨_,inferInstance,Fintype.ofFinite _,f,?_⟩
  intro x hx y hy he
  apply a.injective
  apply Prod.ext
  · ext i
    have hc : ((a x).1 i : ZMod (m+1)) = ((a y).1 i : ZMod (m+1)) :=
      congrFun (congrArg Prod.fst he) i
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
    have hl := mem_range.mp (hm (mem_image_of_mem ev
      (show (x,y,i) ∈ s ×ˢ s ×ˢ univ from
        mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,mem_univ _⟩⟩)))
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_of_lt hl))).symm
  · have hh := congrArg Prod.snd he
    exact hh

/-- A list of laws requires additivity only on these finitely many
supports and sums of supports. -/
def points : List (Law G) → Finset G
  | [] => {0}
  | q :: qs => q.s ∪ (Law.roll (q :: qs)).s ∪ points qs

lemma rollout (ps : List (Law G)) : (Law.roll ps).s ⊆ points ps := by
  cases ps with
  | nil => exact Subset.rfl
  | cons p ps =>
    rw [points]
    exact Subset.trans subset_union_right subset_union_left

variable {K : Type} [AddCommGroup K]

def Compatible (e : G → K) : List (Law G) → Prop
  | [] => e 0 = 0
  | p :: ps => (∀ x ∈ p.s, ∀ y ∈ (Law.roll ps).s, e (x+y) = e x + e y) ∧ Compatible e ps

lemma compatible_of (e : G → K) (ps : List (Law G)) (h0 : e 0 = 0)
    (h : ∀ x ∈ points ps, ∀ y ∈ points ps, e (x+y) = e x + e y) : Compatible e ps := by
  induction ps with
  | nil => exact h0
  | cons p ps ih =>
    have hs : points ps ⊆ points (p :: ps) := by
      rw [points]; exact subset_union_right
    refine ⟨fun x hx y hy ↦ h x ?_ y (hs (rollout ps hy)), ih
      (fun x hx y hy ↦ h _ (hs hx) _ (hs hy))⟩
    rw [points]
    exact mem_union_left _ (mem_union_left _ hx)

lemma finite_model (ps : List (Law G)) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Fintype L) (e : G → AddChar L ℂ),
      Compatible e ps ∧ Set.InjOn e (Law.roll ps).s := by
  let s := points ps
  let H := AddSubgroup.closure (s : Set G)
  have hfg : H.FG := (AddSubgroup.fg_iff H).mpr ⟨_,rfl,s.finite_toSet⟩
  let hgi : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).mpr hfg
  let u (g : G) : H := if h : g ∈ H then ⟨g,h⟩ else 0
  have ht (x : G) (hx : x ∈ s) : x ∈ H := AddSubgroup.subset_closure hx
  have hu (x : G) (hx : x ∈ s) : (u x : G) = x := by simp [u, ht x hx]
  have ha (x) (hx : x ∈ s) (y) (hy : y ∈ s) : u (x+y) = u x + u y := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add, hu x hx, hu y hy]
    simp [u, H.add_mem (ht x hx) (ht y hy)]
  obtain ⟨M,am,fm,f,hf⟩ := reduce_fg (s.image u)
  let d : M →+ AddChar (AddChar M ℂ) ℂ := AddChar.doubleDualEmb
  have hd : Function.Injective d := AddChar.doubleDualEmb_injective
  let e (x : G) := d (f (u x))
  refine ⟨AddChar M ℂ,inferInstance,inferInstance,e,compatible_of e ps ?_ ?_,?_⟩
  · have hz : u 0 = 0 := by apply Subtype.ext; simp [u]
    simp [e,hz]
  · intro x hx y hy
    simp only [e,ha x hx y hy,map_add]
  · intro x hx y hy hxy
    have hu' := hf (mem_image_of_mem u (rollout ps hx))
      (mem_image_of_mem u (rollout ps hy)) (hd hxy)
    rw [← hu x (rollout ps hx), ← hu y (rollout ps hy),hu']

end TruthMines.Results.BernoulliEndpoint
