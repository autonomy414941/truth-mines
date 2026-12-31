module

public import TruthMines.Results.AverageTrace.Witness

/-!
# Local candidate blocks, the first mismatch and right padding
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {x y : Bits} {j i n : ℕ}

lemma split_exists {ι : Type} {x y : List ι} (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ∃ i < n, splitAt x y i := by
  classical
  have hn : x.take n ≠ y.take n := by
    rwa [List.take_of_length_le hx.le,List.take_of_length_le hy.le]
  have he : ∃ t, x.take t ≠ y.take t := ⟨n,hn⟩
  have hs := Nat.find_spec he
  have hm := Nat.find_min' he hn
  have hp : 0 < Nat.find he := Nat.pos_of_ne_zero fun ht => by simp [ht] at hs
  refine ⟨Nat.find he-1,by omega,?_,?_⟩
  · exact of_not_not (Nat.find_min he (by omega))
  rwa [Nat.sub_add_cancel hp]

lemma splitAt.common {ι : Type} {x y : List ι} (h : splitAt x y i) (hj : j ≤ i) : x.take j = y.take j := by
  simpa only [List.take_take,Nat.min_eq_left hj] using congrArg (List.take j) h.1

lemma splitAt.padded (h : splitAt x y i) (hx : i < x.length) (hy : i < y.length)
    (z : Bits) : splitAt (x ++ z) (y ++ z) i := by
  simpa only [splitAt,List.take_append_of_le_length hx,List.take_append_of_le_length hy,
    List.take_append_of_le_length hx.le,List.take_append_of_le_length hy.le] using h

lemma splitAt.block (h : splitAt x y i) (hj : j ≤ i) (hn : i-j < n) :
    splitAt (slice j n x) (slice j n y) (i-j) := by
  simp only [splitAt,slice,List.take_take,Nat.min_eq_left hn,Nat.min_eq_left hn.le]
  constructor
  · rw [List.take_drop,List.take_drop,Nat.add_sub_of_le hj,h.1]
  intro hh
  apply h.2
  rw [show i+1 = j+(i-j+1) by omega,List.take_add (i := j),List.take_add (i := j) (l := y),h.common hj,hh]

lemma splitAt.prepend (h : splitAt x y i) (r : Bits) :
    splitAt (r ++ x) (r ++ y) (r.length+i) := by
  unfold splitAt
  rw [Nat.add_assoc]
  simp only [List.take_add (i := r.length),List.drop_append_length,
    List.take_append_of_le_length (le_refl r.length),List.append_cancel_left_eq]
  exact ⟨h.1,fun hh => h.2 (List.append_cancel_left hh)⟩

namespace Scale

variable {p : Parameter} (s : Scale p)

/-- The virtual source has a known random prefix of length 2D and a known
suffix of B zeroes. A real discrepancy at i is now at 2D+i. -/
def pad : Bits := List.replicate s.B 0

def chunk (x : Bits) (i : ℕ) := slice (s.D+i) (s.D+s.B) (x ++ s.pad)

lemma chunk_size (hx : 2*s.D+i < x.length) : (s.chunk x i).length = s.D+s.B := by
  simp only [chunk,slice,List.length_take,List.length_drop,List.length_append,pad,
    List.length_replicate]
  omega

lemma chunk_split (hx : 2*s.D+i < x.length) (hy : 2*s.D+i < y.length)
    (h : splitAt x y (2*s.D+i)) :
    splitAt (s.chunk x i) (s.chunk y i) s.D := by
  have hh := s.room
  have he := (h.padded hx hy s.pad).block (j := s.D+i) (n := s.D+s.B) (by omega) (by omega)
  rwa [show 2*s.D+i-(s.D+i) = s.D by omega] at he

lemma chunk_decomp (hx : 2*s.D+i < x.length) :
    ∃ v, x ++ s.pad = x.take (s.D+i) ++ (s.chunk x i ++ v) := by
  let z := x ++ s.pad
  refine ⟨(z.drop (s.D+i)).drop (s.D+s.B),?_⟩
  rw [chunk,slice,show x ++ s.pad = z by rfl,List.take_append_drop]
  simpa only [z,List.take_append_of_le_length (show s.D+i ≤ x.length by omega)] using
    (List.take_append_drop (s.D+i) z).symm

lemma chunk_witness (h : ¬ s.exceptional) (hg : s.b.good s.k s.eta x)
    (hx : 2*s.D+i < x.length) (hy : 2*s.D+i < y.length) (hs : splitAt x y (2*s.D+i)) :
    ∃ f, s.separates (x.take (s.D+i)) (s.chunk x i) (s.chunk y i) f := by
  refine s.late h ?_ (s.chunk_size hx) (s.chunk_size hy) (s.chunk_split hx hy hs)
  intro z hz
  have hv : z ≤ x.length - (s.D+i) := by omega
  have he : x.take (s.D+i) ++ (s.chunk x i).take z = x.take (s.D+i+z) := by
    rw [chunk,slice,List.take_take,Nat.min_eq_left (show z ≤ s.D+s.B by omega),
      List.drop_append_of_le_length (show s.D+i ≤ x.length by omega),
      List.take_append_of_le_length (by rwa [List.length_drop]),← List.take_add]
  rw [he]
  have := s.enough
  exact hg _ (by omega) (by omega)

end Scale

end

end TruthMines.Results.AverageTrace
