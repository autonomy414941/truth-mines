module

public import TruthMines.Results.SignedBall.Coverage
public import TruthMines.Results.NonpartitionableBall.Signed
public import Mathlib.Data.Finset.Interval

/-!
# From partial labelings to real face weights

Check both changes of index. The total ranges over all realized
partial labelings, while the interval up to a row ranges over all
domains containing the lower endpoint's domain.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset NonpartitionableBall AmpleObstruction

variable {X : Type} [DecidableEq X] [Fintype X]

def readFace (u : Finset (X × Bool)) : Pair X := (u.image Prod.fst, (u.filter fun a => a.2 = true).image Prod.fst)

omit [Fintype X] in
theorem read_signed (s x : Finset X) : readFace (signed s x) = (s,s ∩ x) := by
  apply Prod.ext
  · ext i
    simp [readFace, signed]
  ext i
  simp [readFace]

theorem signed_read {u : Finset (X × Bool)} {x : Finset X} (hu : u ⊆ signed univ x) :
    signed (readFace u).1 x = u := by
  ext ⟨i,b⟩
  rw [mem_signed]
  constructor
  · rintro ⟨hi,he⟩
    obtain ⟨⟨j,c⟩,hj,hji⟩ := mem_image.mp hi
    change j = i at hji
    subst j
    rw [← he, (mem_signed.mp (hu hj)).2]
    exact hj
  exact fun h => ⟨mem_image_of_mem Prod.fst h, (mem_signed.mp (hu h)).2⟩

theorem read_sub {u : Finset (X × Bool)} {x : Finset X} (hu : u ⊆ signed univ x) :
    readFace u = ((readFace u).1, (readFace u).1 ∩ x) := by
  have he := read_signed (readFace u).1 x
  rwa [signed_read hu] at he

theorem sum_faces (C : Finset (Finset X)) (w : Pair X → ℝ)
    [DecidablePred (· ∈ generated univ C)] :
    (∑ u with u ∈ generated univ C, w (readFace u)) = score (hit C) w := by
  have eq : score (hit C) w = ∑ q with q.2 ∈ traces C q.1, w q := by
    simp only [score, hit, ite_mul, one_mul, zero_mul, sum_filter]
  rw [eq]
  refine sum_bij' (fun u _ => readFace u) (fun q _ => signed q.1 q.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    obtain ⟨x, hx, hux⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr
      ⟨x, hx, (congrArg Prod.snd (read_sub hux)).symm⟩⟩
  · rintro ⟨s,y⟩ h
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp h).2
    change s ∩ x = y at he
    subst y
    refine mem_filter.mpr ⟨mem_univ _, x, hx, signed_sub_iff.mpr ?_⟩
    exact fun i hi => by simp [hi]
  · intro u hu
    obtain ⟨x, hx, hux⟩ := (mem_filter.mp hu).2
    have eq := congrArg Prod.snd (read_sub hux)
    change (readFace u).2 = _ ∩ x at eq
    rw [eq]
    refine Eq.trans ?_ (signed_read hux)
    exact signed_agree (fun i hi => by simp [hi])
  rintro ⟨s,y⟩ h
  obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp h).2
  change s ∩ x = y at he
  subst y
  simp [read_signed]

theorem sum_interval {u : Finset (X × Bool)} {x : Finset X} (hu : u ⊆ signed univ x)
    (w : Pair X → ℝ) :
    (∑ v ∈ Icc u (signed univ x), w (readFace v)) =
      ∑ t with (readFace u).1 ⊆ t, w (t,t ∩ x) := by
  refine sum_bij' (fun v _ => (readFace v).1) (fun t _ => signed t x) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, image_subset_image (mem_Icc.mp hv).1⟩
  · intro t ht
    exact mem_Icc.mpr ⟨(sub_signed_iff hu).mpr (mem_filter.mp ht).2, signed_mono (subset_univ _)⟩
  · exact fun _ hv => signed_read (mem_Icc.mp hv).2
  · intro t _
    rw [read_signed]
  exact fun v hv => congrArg w (read_sub (mem_Icc.mp hv).2)

end TruthMines.Results.SignedBall
