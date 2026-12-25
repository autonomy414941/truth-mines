module

public import TruthMines.Results.CycleAgreement.Paths

/-!
# Choosing distinct serialization positions within the call intervals
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

variable {k : ℕ}

def key (t d : ℕ) (i : Port k) := (t * (k+2) + d) * (k+1) + i.val

theorem pack_lt {x y u v b : ℕ} (h : x < y) (hu : u < b) :
    x*b + u < y*b + v := by
  have := Nat.mul_le_mul_right b h
  rw [Nat.succ_mul] at this
  omega

theorem key_time {t u d e : ℕ} {i j : Port k} (h : t < u) (hd : d ≤ k+1) :
    key t d i < key u e j := pack_lt (pack_lt h (by omega)) i.isLt

theorem key_depth {t u d e : ℕ} {i j : Port k} (h : t ≤ u) (hd : d < e) :
    key t d i < key u e j := by
  apply pack_lt _ i.isLt
  have := Nat.mul_le_mul_right (k+2) h
  omega

theorem key_port {t u d e : ℕ} {i j : Port k} (h : key t d i = key u e j) : i = j := by
  apply Fin.ext
  have eq := congrArg (· % (k+1)) h
  simpa [key,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using eq

namespace Schedule

open Relation

variable (s : Schedule k) (a : Port k → Port k)

def deadline (i : Port k) :=
  Nat.find (show ∃ r, ∃ j, s.Reach a i j ∧ s.judge j = r from ⟨_,i,.refl,rfl⟩)

def ancestors (j : Port k) := univ.filter fun i => s.Reach a i j

def stamp (i : Port k) := key (s.deadline a i) (s.ancestors a i).card i

variable {s a} {i j : Port k}

theorem realizes (s : Schedule k) (a : Port k → Port k) (i : Port k) :
    ∃ j, s.Reach a i j ∧ s.judge j = s.deadline a i := by
  exact Nat.find_spec (show ∃ r, ∃ j, s.Reach a i j ∧ s.judge j = r from ⟨_,i,.refl,rfl⟩)

theorem before_end (p : s.Reach a i j) : s.deadline a i ≤ s.judge j :=
  Nat.find_min' _ ⟨j,p,rfl⟩

theorem after_post (h : s.Legal a) (i : Port k) : s.post i < s.deadline a i := by
  obtain ⟨j,e,r⟩ := s.realizes a i
  rw [← r]
  exact interval h e

theorem depth_le (s : Schedule k) (a : Port k → Port k) (i : Port k) :
    (s.ancestors a i).card ≤ k+1 := by
  simpa only [Port,Fintype.card_fin] using card_le_univ (s.ancestors a i)

theorem mem_anc : i ∈ s.ancestors a j ↔ s.Reach a i j := by
  rw [ancestors,mem_filter,and_iff_right (mem_univ _)]

theorem positive (s : Schedule k) (a : Port k → Port k) (i : Port k) :
    0 < (s.ancestors a i).card := card_pos.mpr ⟨i,mem_anc.mpr .refl⟩

theorem edge_stamp (h : s.Legal a) (e : s.Edge a i j) :
    s.stamp a i < s.stamp a j := by
  apply key_depth
  · obtain ⟨p,hp,r⟩ := s.realizes a j
    rw [← r]
    exact before_end ((ReflTransGen.single e).trans hp)
  · apply card_lt_card
    refine ⟨fun p hp => mem_anc.mpr ((mem_anc.mp hp).tail e),?_⟩
    intro le
    have r := mem_anc.mp (le (mem_anc.mpr (ReflTransGen.refl : s.Reach a j j)))
    exact acyclic h (TransGen.head' e r) rfl

theorem stamp_inj (s : Schedule k) (a : Port k → Port k) : Injective (s.stamp a) :=
  fun _ _ e => key_port e

theorem ordered_iff (h : s.Legal a) : s.stamp a i < s.stamp a (succ i) ↔ s.Own a i := by
  refine ⟨fun lt => by_contra fun hn => ?_,fun own => edge_stamp h (.inl ⟨own,rfl⟩)⟩
  exact lt.asymm (edge_stamp h (.inr ⟨hn,rfl⟩))

end Schedule

end TruthMines.Results.CycleAgreement
