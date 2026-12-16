module

public import TruthMines.FractionalDP.Selection

/-!
# Correspondence covers and locally injective projections
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.FractionalDP

variable {V : Type*}

variable {W : Type*} {G : SimpleGraph V} {t d q : ℕ}

/-- A q-fold DP-cover in the independent-list convention. Each color
has a unique host and each host has q colors. Edges project to base
edges, so lists are independent. Local injectivity makes the conflicts
between any two lists a matching, which may be partial or empty. -/
structure Cover (G : SimpleGraph V) (q : ℕ) (W : Type*) [Fintype W] where
  H : SimpleGraph W
  host : W → V
  size : ∀ v, #(univ.filter fun i => host i = v) = q
  project : ∀ {i j}, H.Adj i j → G.Adj (host i) (host j)
  matching : ∀ {i j k}, H.Adj i j → H.Adj i k → host j = host k → j = k

namespace Cover

variable [Fintype W] (C : Cover G q W)

def part (v : V) := univ.filter fun i => C.host i = v

theorem card_part (v : V) : #(C.part v) = q := C.size v

theorem inj {B : Finset W} {x : W} (h : ∀ j ∈ B, C.H.Adj x j) :
    Set.InjOn C.host B :=
  fun _ hi _ hj => C.matching (h _ hi) (h _ hj)

theorem lift_free (free : FanFree G t) : FanFree C.H t := by
  intro x B h R hr U hu r u edges
  have inj := C.inj h
  apply free (C.host x) (B.image C.host) ?_ (R.image C.host)
    (image_mono C.host hr) (U.image C.host) (image_mono C.host hu) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact C.project (h i hi)
  · exact (card_image_iff.mpr (inj.mono (coe_subset.mpr hr))).trans r
  · exact (card_image_iff.mpr (inj.mono (coe_subset.mpr hu))).trans u
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact C.project (edges ha hb)

variable [Fintype V]

include C in
theorem card : Fintype.card W = Fintype.card V * q := by
  have maps : Set.MapsTo C.host (↑(univ : Finset W)) (↑(univ : Finset V)) :=
    fun _ _ => mem_univ _
  have h := card_eq_sum_card_fiberwise maps
  simpa only [C.size, sum_const, card_univ, smul_eq_mul] using h

theorem degree (x : W) : #(univ.filter (C.H.Adj x)) ≤ Fintype.card V := by
  rw [← card_univ]
  exact card_le_card_of_injOn C.host (fun _ _ => mem_univ _)
    (C.inj (fun _ h => (mem_filter.mp h).2))

end Cover

end TruthMines.FractionalDP
