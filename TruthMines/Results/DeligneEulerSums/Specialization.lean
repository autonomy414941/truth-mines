module

public import TruthMines.Results.DeligneEulerSums.Generators
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Actor.Transfer
import TruthMines.Core.NumberTheory.Transcendence.Fields.Core

/-!
# Arithmetic specialization at an extra endpoint

We keep the motion of the transport as well as that of the associator.
A joint partial specialization respects both the shuffle product and
the distribution identity, so the abstract density argument applies.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor Arithmetic

variable {A B : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {I : Type*} {k : Shift r}

theorem shuffle_specialize (G : Graph) (h : ∀ w, G.edge (A w) (B w)) (ha : IsShuffle A) :
    IsShuffle B where
  nil := G.uniq (h []) (ha.nil.symm ▸ G.one)
  shuffle u v := by
    have sums (s : List (List Bool)) :
        G.edge (s.map A).sum (s.map B).sum := by
      induction s with
      | nil => exact G.zero
      | cons w s ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        exact G.add (h w) ih
    apply G.uniq (sums (shuffles u v))
    rw [← shuffleSum, ha.shuffle]
    exact G.mul (h u) (h v)

theorem Distribution.specialize {C D : Series₂} (h : Distribution A B) (G : Graph)
    (ha : ∀ w, G.edge (A w) (C w)) (hb : ∀ w, G.edge (B w) (D w)) :
    Distribution C D := by
  intro n hn
  have two : G.edge 2 2 := by simpa using G.rat 2
  have t := G.pow two (n-1)
  apply G.uniq (G.mul t (hb (word [n])))
  rw [h n hn, sub_eq_add_neg]
  exact G.mul (G.add G.one (G.neg t)) (ha _)

/-- The same numerical specialization acts on both transports,
the period, and each auxiliary number. -/
def Joint (k : Shift r) (B : Series₂) (u v : Γ → I → ℂ) : Prop :=
  ∀ s, ∃ G : Graph,
    G.edge period (r.ι (r.χ s) * period) ∧
    (∀ w, G.edge (A w) (r.Z s w)) ∧
    (∀ w, G.edge (B w) (k.point B s w)) ∧
    ∀ i, G.edge (u s i) (v s i)

variable {u v : Γ → I → ℂ}

theorem Joint.generators {r : Actor A Γ} {k : Shift r} (h : Joint k B u v) (hb : IsShuffle B)
    (hd : Distribution A B) (hx : ∃ q : ℚ, B [false] = q * period)
    (hy : ∃ s i, r.χ s = 1 ∧ u s i = B [true] ∧ v s i ≠ u s i) :
    Generators k B where
  shuffle := hb
  orbit s := by
    obtain ⟨G, -, -, hp, -⟩ := h s
    exact shuffle_specialize G hp hb
  ordinary s := by
    obtain ⟨G, -, ha, -⟩ := h s
    exact shuffle_specialize G ha r.kz.toIsShuffle
  distribution := hd
  preserves s := by
    obtain ⟨G, -, ha, hp, -⟩ := h s
    exact hd.specialize G ha hp
  kummer := by
    obtain ⟨s, i, hs, hu, hv⟩ := hy
    obtain ⟨q, hq⟩ := hx
    obtain ⟨G, ht, -, hp, he⟩ := h s
    rw [hs, map_one, one_mul] at ht
    have movement (b : Bool) :
        k.point B s [b] - B [b] = period * k.D s [b] := by
      simpa using k.initial hb.nil (k.first s) (w := [b]) (by simp)
    refine ⟨s, hs, ?_, ?_⟩
    · have eq : k.point B s [false] = B [false] := by
        apply G.uniq (hp [false])
        rw [hq]
        exact G.mul (G.rat q) ht
      exact (mul_eq_zero.mp ((movement false).symm.trans (sub_eq_zero.mpr eq))).resolve_left
        period_ne
    · intro heq
      have e := movement true
      rw [heq, mul_zero] at e
      apply hv
      rw [hu]
      exact (G.uniq (he i) (hu.symm ▸ hp [true])).trans (sub_eq_zero.mp e)

theorem Joint.independent {J : Type*} (h : Joint k B u v)
    (hb : aug B = 1) (w : J → List Bool) (hi : Function.Injective w)
    (tests : ∀ j, ∃ a s, Test k (w j) a s) :
    AlgebraicIndependent qbar (values B w period) := by
  apply AlgebraicIndependent.algebraicClosure
  rw [algebraicIndependent_iff]
  intro p hp
  apply k.dense hb hi tests
  intro s
  obtain ⟨G, ht, -, hB, -⟩ := h s
  have e : ∀ j, G.edge (values B w period j) (k.coords B w s j) := by
    rintro (_|j)
    · exact ht
    · exact hB _
  apply G.eq_zero
  rw [← hp]
  exact G.mv e p

def indexWord (x : Index) := word x.val

theorem indexWord_injective : Function.Injective indexWord := by
  intro x y he
  exact Subtype.ext (word_injective x.property.positive y.property.positive he)

theorem Joint.deligne {r : Actor A Γ} {k : Shift r} (h : Joint k B u v) (hb : IsShuffle B)
    (hd : Distribution A B) (hx : ∃ q : ℚ, B [false] = q * period)
    (hy : ∃ s i, r.χ s = 1 ∧ u s i = B [true] ∧ v s i ≠ u s i) :
    AlgebraicIndependent qbar (values B indexWord period) :=
  h.independent hb.nil _ indexWord_injective (h.generators hb hd hx hy).tests

/-- Subtract the constant term of the Betti cocycle. -/
def shiftOfCocycle (r : Actor A Γ reflFlag) (d : Γ → Words ℤ_[2] Bool)
    (ha : ∀ s, aug (d s) = 1) (hi : d 1 = 1)
    (hm : ∀ s t, d (s*t) = d s * r.φ s (d t)) : Shift r where
  D s := Series.map r.ι (d s) - 1
  aug_zero s := by simp [ha]
  identity := by simp [hi]
  law s t := by
    rw [hm, map_mul, r.map_φ, map_sub, map_one, add_sub_cancel, mul_sub, mul_one]
    abel

theorem joint_integral_of_attached {reflFlag : Bool} {I : Type} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {m : LoopModel} {e : ℤ_[2] →+* ℂ} {χ : Γ →* ℤ_[2]} {u v : Γ → I → ℂ}
    (h : m.Attached e χ u v reflFlag) :
    ∃ r : Actor m.A.val Γ reflFlag, r.ι = e ∧ r.χ = χ ∧
      ∃ k : Shift r, Joint k (m.B false).val u v ∧
        ∀ s w, ∃ z : ℤ_[2], k.D s w = r.ι z := by
  obtain ⟨r, hr, hc, d, ha, hi, hm, hj⟩ := h
  refine ⟨r, hr, hc, shiftOfCocycle r d ha hi hm, ?_, ?_⟩
  case refine_2 =>
    intro s w
    refine ⟨(d s - 1) w, ?_⟩
    change (Series.map r.ι (d s) - 1) w = (Series.map r.ι (d s - 1)) w
    rw [map_sub, map_one]
  intro s
  obtain ⟨G, ht, hA, hB, hu⟩ := hj s
  refine ⟨G, ht, ?_, ?_, hu⟩
  · rw [Z, ← map_h]
    exact hA
  · simp only [Shift.point, shiftOfCocycle, add_sub_cancel]
    exact hB

theorem joint_of_attached {I : Type} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {m : LoopModel} {e : ℤ_[2] →+* ℂ} {χ : Γ →* ℤ_[2]} {u v : Γ → I → ℂ}
    (h : m.Attached e χ u v) :
    ∃ r : Actor m.A.val Γ, r.ι = e ∧ r.χ = χ ∧
      ∃ k : Shift r, Joint k (m.B false).val u v := by
  obtain ⟨r, he, hc, k, joint, _⟩ := joint_integral_of_attached h
  exact ⟨r, he, hc, k, joint⟩

end TruthMines.Results.DeligneEulerSums
