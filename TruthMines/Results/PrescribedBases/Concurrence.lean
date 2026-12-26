module

public import TruthMines.Results.PrescribedBases.Tags

/-! # Sparsity for witnesses at different offsets in one bucket -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {T I : Type} {h b : ℕ} (B : Layer T h)

abbrev Marks (B : Layer T h) := ZMod (B.q * B.q)
abbrev Choice (B : Layer T h) := (T → Marks B) × ZMod B.q

def Event (tag : I → Tag T h b) (P : I → Finset T) (v : I → Marks B)
    (a : Choice B) : Prop :=
  ∃ y : Marks B, ∀ i, ∃ u : T → (B.join B).U,
    y + (tag i).1.val * step a.2 =
      (tag i).2.shift a.1 + v i + ∑ l ∈ P i, (B.join B).A l (u l)

variable {B} [Fintype I] [Fintype T] {ε : ℝ} {tag : I → Tag T h b} {P : I → Finset T}

theorem different_sets (hs : Complete B ε) (hp : Critical h P) (v : I → Marks B)
    {i j : I} (hne : (tag i).2 ≠ (tag j).2) : Rare ε (Event B tag P v) := by
  obtain ⟨l, hi, hj⟩ := Band.distinguish hne
  let c := univ.filter fun k => l ∈ (tag k).2.val
  have he (k) : k ∈ c ↔ l ∈ (tag k).2.val := by simp [c]
  have hr := hs I P c hp ⟨i, (he i).mpr hi⟩ ⟨j, mt (he j).mp hj⟩
  apply rare_slice (fun z : Marks B => (Band.impulse l z, (0 : ZMod B.q)))
  rintro ⟨t,z⟩
  let w (k : I) := (tag k).2.shift t + v k - (tag k).1.val * step z
  apply (Layer.join_low B hr (le_refl ε) w).of_imp
  rintro x ⟨y, hy⟩
  refine ⟨y, fun k => ?_⟩
  obtain ⟨u, hu⟩ := hy k
  refine ⟨u, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, add_zero, map_add, Band.shift_impulse] at hu
  rw [eq_sub_iff_add_eq.mpr hu]
  simp only [he, Layer.join]
  unfold w
  abel

theorem same_set (hs : Complete B ε) (hp : Critical h P) (hε : 0 ≤ ε)
    (v : I → Marks B) {i j : I} (hij : (tag i).1.val < (tag j).1.val)
    (hu : (P i ∪ P j).card ≤ h) :
    Rare (b * ((h : ℝ) ^ h * ε)) (Event B tag P v) := by
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have hpair := only_pair hp hn hu
  have hr := hs I P {i} hp (singleton_nonempty i) ⟨j, by simp [hn.symm]⟩
  let d := (tag j).1.val - (tag i).1.val
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hb : d ≤ b := (Nat.sub_le ..).trans (tag j).1.isLt.le
  apply rare_slice (fun z : ZMod B.q => ((0 : T → Marks B), z))
  rintro ⟨t,z⟩
  let w (k : I) := (tag k).2.shift t + v k - (tag k).1.val * step z
  apply (rare_multiple hd hb (stacked_slice hp hr hε w)).of_imp
  rintro x ⟨y, hy⟩
  refine ⟨y + (tag j).1.val * up B.q B.q x, fun k => ?_⟩
  obtain ⟨u, ha⟩ := hy k
  refine ⟨u, ?_⟩
  have he : step (z + x) = step z + up B.q B.q x := by simp [step, add_assoc]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, he, mul_add] at ha
  have hm : up B.q B.q (d * x) = d * up B.q B.q x := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rw [eq_sub_iff_add_eq.mpr ha, hm]
  unfold w
  rcases hpair k with rfl | rfl
  · rw [ite_eq_left (mem_singleton_self _), show (d : Marks B) =
      (tag j).1.val - ((tag k).1.val : Marks B) from Nat.cast_sub hij.le, sub_mul]
    abel
  · rw [ite_eq_right (by simp [hn.symm] : k ∉ ({i} : Finset I))]
    abel

theorem sparse_event (hs : Complete B ε) (hp : Critical h P) (hε : 0 ≤ ε)
    (v : I → Marks B) (ht : Function.Injective tag) (hu : ∀ i, P i ⊆ (tag i).2.val) :
    Rare (ε + b * ((h : ℝ) ^ h * ε)) (Event B tag P v) := by
  by_cases he : ∀ i j, (tag i).2 = (tag j).2
  · obtain ⟨i, j, hij⟩ := distinct_offsets ht hp.many he
    have hc : (P i ∪ P j).card ≤ h := by
      rw [← (tag i).2.property]
      exact card_le_card (union_subset (hu i) (by rw [he i j]; exact hu j))
    exact le_trans (same_set hs hp hε v hij hc)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hε) (by positivity))
  · push Not at he
    obtain ⟨i, j, hij⟩ := he
    exact le_trans (different_sets hs hp v hij)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

end TruthMines.Results.PrescribedBases
