module

public import TruthMines.Results.SymplecticOdd.Transfer
public import TruthMines.Results.SymplecticOdd.Averages
public import TruthMines.Results.SymplecticOdd.OddTurn
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V} {A : Action G V Λ} {r a k : G} {x y d : V}
  {W : Submodule ℝ V} {H : Subgroup G}

/-- Enough symmetry on the local fixed space to exclude every odd
alternating degree. Empty fixed directions are allowed. -/
def Suppressed (A : Action G V Λ) (H : Subgroup G) (x : V) (W : Submodule ℝ V) : Prop :=
  ∃ r d, Local A H x W r d ∧
    ((∀ v ∈ axis A H W, A.ρ r v = -v) ∨ Turn (A.ρ r).toLinearMap (axis A H W))

def EvenBlock (A : Action G V Λ) (W : Submodule ℝ V) : Prop :=
  ∀ H x, (∀ a ∈ H, A.act a x - x ∈ Λ) → Suppressed A H x W

lemma suppressed_zero (he : ∀ v ∈ axis A H W, v = 0) : Suppressed A H x W := by
  refine ⟨1,0,⟨?_,fun a _ => Commute.one_left a,(axis A H W).zero_mem,step_zero A x⟩,
    Or.inl (fun v hv => by simp [he v hv])⟩
  rintro _ ⟨v,rfl⟩
  rw [move_apply,rho_one,sub_self]
  exact W.zero_mem

lemma Local.axis_mem (l : Local A H x W r d) (hy : y ∈ axis A H W) :
    A.ρ r y ∈ axis A H W := by
  refine ⟨supported_mem l.support hy.1,?_⟩
  intro i hi
  rw [← rho_mul,← (l.central i hi).eq,rho_mul,hy.2 i hi]

lemma Local.suppress (l : Local A H x W r d) (hd : finrank ℝ (axis A H W) ≤ 4)
    (ht : ∀ v ∈ axis A H W, A.ρ r (A.ρ r v) = -(v + A.ρ r v)) :
    Suppressed A H x W :=
  ⟨r,d,l,Or.inr ⟨fun _ => l.axis_mem,ht,hd⟩⟩

variable [Finite G] [FiniteDimensional ℝ V]

lemma suppress_part (hs : Suppressed A H x W) (hw : Block A W)
    (hx : ∀ a ∈ H, A.act a x - x ∈ Λ) :
    ∃ k, preserves A H x k ∧
      (∀ a, Away A H W a → ∀ v ∈ part A H (push A a W), A.ρ k v = v) ∧
      ((∀ v ∈ part A H W, A.ρ k v = -v) ∨ Turn (A.ρ k).toLinearMap (part A H W)) := by
  obtain ⟨r,d,l,e⟩ := hs
  obtain ⟨k,hk,he,ho⟩ := l.transfer hw hx
  refine ⟨k,hk,?_,?_⟩
  · rintro a ha _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change A.ρ k (total A H (A.ρ a y)) = total A H (A.ρ a y)
    rw [total_comm hk.1,ho _ ha _ hy]
  rw [part_axis]
  rcases e with e|e
  · left
    rintro _ ⟨v,hv,rfl⟩
    rw [total_comm hk.1,he _ hv.1,e v hv,map_neg]
  right
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,l.axis_mem hv,?_⟩
    change _ = A.ρ k _
    rw [total_comm hk.1,he _ hv.1]
  · rintro _ ⟨v,hv,rfl⟩
    change A.ρ k (A.ρ k _) = -(_ + A.ρ k _)
    have es : A.ρ r (A.ρ r v) = -(v + A.ρ r v) := e.sq _ hv
    rw [total_comm hk.1,he _ hv.1,total_comm hk.1,he _ (l.axis_mem hv).1,es,
      map_neg,map_add]
  · exact (Submodule.finrank_map_le _ _).trans e.small

lemma Block.parity (hw : Block A W) (h : ∀ a, EvenBlock A (push A a W)) :
    ¬oddComponent A := by
  classical
  rintro ⟨H,x,n,w,hx,hn,⟨u,hu,hwu⟩,hi⟩
  obtain ⟨v,hv,he⟩ := choose_inputs hwu (B := fun _ =>
    ⋃ a : G, (part A H (push A a W) : Set V)) (fun i => part_span hw (hu i))
  choose p hp using fun i => Set.mem_iUnion.mp (he i)
  let P (a : G) := part A H (push A a W)
  let c (i : Fin n) : Set.range P := ⟨P (p i),p i,rfl⟩
  obtain ⟨⟨_,a,rfl⟩,hs⟩ := odd_fiber hn c
  let s := Finset.univ.filter fun i => c i = ⟨P a,a,rfl⟩
  have hm (i : Fin n) : i ∈ s ↔ P (p i) = P a := by
    simp [s,c,Subtype.ext_iff]
  have he' (i) (h' : i ∈ s) : v i ∈ P a := by
    rw [← (hm _).mp h']
    exact hp i
  obtain ⟨k,hk,ho,hk'⟩ := suppress_part (h a H x hx) (hw.translate a) hx
  have hall (i) : v i ∈ tangent A H := part_le A H _ (hp i)
  have off (i) (h' : i ∉ s) : A.ρ k (v i) = v i := by
    have e : push A (p i * a⁻¹) (push A a W) = push A (p i) W := by
      rw [← push_mul,inv_mul_cancel_right]
    apply ho (p i * a⁻¹) _ (v i) (by rw [e]; exact hp i)
    intro b hb heq
    rw [e] at heq
    apply h'
    rw [hm]
    unfold P
    rw [heq,part_push hb]
  apply hv
  rcases hk' with en|et
  · exact sign_inputs hs (hi _ hk _ hall) (fun i h' => en _ (he' _ h')) off
  · exact et.zero (part_le A H _) (fun u hu => hi _ hk _ hu) hs hall he' off

end TruthMines.Results.SymplecticOdd
