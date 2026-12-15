module

public import TruthMines.SparseFractions.Quadratic
public import TruthMines.ContinuedFractions.Tails
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Obstructions from equal tails

Removing or prepending a finite word does not affect membership in a
given subfield. A constant tail belongs to a quadratic field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {I : Type} {a : ℤ} {d : I → ℕ → ℤ}

/-- Every word differs infinitely often from the background and from every other word. -/
def DistinctTails (a : ℤ) (d : I → ℕ → ℤ) : Prop :=
  (∀ i, ∃ᶠ n in atTop, d i n ≠ a) ∧ (∀ i j, i ≠ j → ∃ᶠ n in atTop, d i n ≠ d j n)

theorem tail_mem {e : ℕ → ℤ} {x : ℕ → ℝ} (hx : Expansion e x)
    (L : IntermediateField ℚ ℝ) (N : ℕ) : x N ∈ L ↔ x 0 ∈ L := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    constructor
    · intro h
      rw [← inv_eq_of_mul_eq_one_left (hx.step n)]
      exact L.inv_mem (L.add_mem (L.intCast_mem _) h)
    · intro h
      have hv := L.inv_mem h
      rw [inv_eq_of_mul_eq_one_right (hx.step n)] at hv
      simpa using L.sub_mem hv (L.intCast_mem (e n))

theorem same_tail {e f : ℕ → ℤ} {b c : ℕ} (he : Alphabet e b) (hf : Alphabet f c)
    (h : ∀ᶠ n in atTop, e n = f n) (L : IntermediateField ℚ ℝ) :
    value e ∈ L ↔ value f ∈ L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨x,hx⟩ := he.exists_expansion
  obtain ⟨y,hy⟩ := hf.exists_expansion
  have ht := hx.tail N
  have hl : tail e N = tail f N := funext fun k => hN _ (Nat.le_add_right _ _)
  rw [hl] at ht
  have hv : x N = y N := congrFun (ht.unique (hf.tail N) (hy.tail N)) 0
  rw [hx.value_eq he,hy.value_eq hf,← tail_mem hx L N,← tail_mem hy L N,hv]

theorem constant_tail {e : ℕ → ℤ} {b : ℕ} (he : Alphabet e b)
    (ha : 1 ≤ a) (h : ∀ᶠ n in atTop, e n = a) : IsAlgebraic ℚ (value e) := by
  obtain ⟨K,_,_,⟨r⟩⟩ := root_exists ha
  have hf : Alphabet (fun _ => a) a.toNat := fun _ => ⟨ha,by dsimp; omega⟩
  have hx : Expansion (fun _ => a) (fun _ => r.σ r.θ) :=
    ⟨fun _ => ⟨r.pos.le,r.lt_one.le⟩,fun _ => r.norm_eq⟩
  rw [← mem_algebraicClosure_iff,same_tail he hf h,hx.value_eq hf,mem_algebraicClosure_iff]
  exact (IsAlgebraic.of_finite ℚ r.θ).algHom r.σ.toRatAlgHom

theorem distinct_of_independent (ha : 1 ≤ a) (hd : ∀ i, ∃ b, Alphabet (d i) b)
    (hi : AlgebraicIndependent ℚ (fun i => value (d i))) : DistinctTails a d := by
  constructor
  · intro i
    obtain ⟨_,h⟩ := hd i
    by_contra! hh
    exact hi.transcendental i (constant_tail h ha hh)
  · intro i j hij
    obtain ⟨_,he⟩ := hd i
    obtain ⟨_,hf⟩ := hd j
    by_contra! hh
    have ht := IntermediateField.transcendental_adjoin_iff.mpr
      (hi.transcendental_adjoin (s := {j}) (i := i) hij)
    rw [Set.image_singleton] at ht
    let L := IntermediateField.adjoin ℚ {value (d j)}
    have hm : value (d i) ∈ L := (same_tail he hf hh L).mpr
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    exact ht (isAlgebraic_algebraMap (⟨value (d i),hm⟩ : L))

end TruthMines.SparseFractions
