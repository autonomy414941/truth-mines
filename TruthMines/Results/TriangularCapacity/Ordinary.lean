module

public import TruthMines.Results.TriangularCapacity.Exceptional
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Lifting codes into the ordinary part of a block

For each fixed bit pattern delete exactly the sums already occupied
by the boxes using an exceptional symbol. The remaining sums form
the alphabet of a smaller triangular graph.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

variable {A G : Type} [Fintype A] [AddCommGroup G] [Fintype G]

def available (c : A ↪ G) (b : A → Bool) : Finset G :=
  univ \ ({i | b i = false} : Finset A).image c

omit [AddCommGroup G] in
theorem available_card (c : A ↪ G) (b : A → Bool) :
    #(available c b) + #{i | b i = false} = Fintype.card G := by
  let s := ({i | b i = false} : Finset A).image c
  have h := card_sdiff_add_card_eq_card (subset_univ s)
  unfold s at h
  rw [card_image_of_injective _ c.injective, card_univ] at h
  exact h

def inside (c : A ↪ G) (b : A → Bool) : Region A (Alpha G) :=
  fun x => (∀ j, x j ≠ none) ∧ (∀ j, bit (x j) = b j) ∧ total x ∈ available c b

def inner (c : A ↪ G) : Region A (Alpha G) :=
  fun x => ∃ b, inside c b x

theorem disjoint_parts (c : A ↪ G) (x : A → Alpha G) (h : outer c x) (g : inner c x) :
    False := by
  obtain ⟨i, -, p⟩ := h
  obtain ⟨b, nx, bits, s⟩ := g
  obtain ⟨a, e⟩ := p.resolve_left (nx i)
  apply (mem_sdiff.mp s).2
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (bits i).symm.trans a⟩, e.symm⟩

variable {k : ℕ}

private def pairTile (char : ∀ a : G, a+a = 0)
    (b : Fin (k+1) → Bool) (u : Bool → G) (i : Orbits G k) :
    Box (Fin (k+1)) (Alpha G) :=
  fun j w => some (orbit char (u false) (u true - u false) i j w, b j)

private theorem pair_sum (char : ∀ a : G, a+a = 0)
    (b : Fin (k+1) → Bool) (u : Bool → G) (i : Orbits G k) (w : Fin (k+1) → Bool) :
    ∃ a, total (point (pairTile char b u i) w) = u a := by
  rcases orbit_sum char (u false) (u true - u false) i w with h|h
  · exact ⟨false,h⟩
  · rw [add_sub_cancel] at h
    exact ⟨true,h⟩

private def sumLayers (char : ∀ a : G, a+a = 0)
    (c : Fin (k+1) ↪ G) (b : Fin (k+1) → Bool) :
    Layers (inside c b) ↥(available c b) G (Orbits G k) where
  label := total
  embed := Subtype.val
  inj := Subtype.val_injective
  tile u := pairTile char b (fun a => (u a).val)
  uses u _ := pair_sum char b (fun a => (u a).val)
  fits := by
    intro u _ i w
    refine ⟨fun _ => by simp [point, pairTile], fun _ => rfl, ?_⟩
    obtain ⟨a, h⟩ := pair_sum char b (fun a => (u a).val) i w
    rw [h]
    exact (u a).property
  sep := by
    intro u hu i j w z h
    have ne : (u true).val - (u false).val ≠ 0 :=
      sub_ne_zero.mpr (Subtype.val_injective.ne (hu.ne (by decide)))
    exact orbit_sep char (u false).val _ ne i j w z
      (funext fun a => congrArg value (congrFun h a))

theorem inner_rate (char : ∀ a : G, a+a = 0) (c : Fin (k+1) ↪ G)
    (r : (Fin (k+1) → Bool) → ℝ)
    (hr : ∀ b, Full ↥(available c b) (r b)) :
    Rate (inner c) (((↑(Fintype.card G / 2) : ℝ)^k) * ∑ b, r b) := by
  have h := mix_rates (inside c) (inner c) (fun b b' _ hb hc =>
    funext fun a => (hb.2.1 a).symm.trans (hc.2.1 a)) (fun b _ e => ⟨b,e⟩)
    _ (fun b => (sumLayers char c b).lift (hr b))
  simpa only [← mul_sum, Orbits, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

end TruthMines.Results.TriangularCapacity
