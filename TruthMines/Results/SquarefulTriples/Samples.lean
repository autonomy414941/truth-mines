module

public import TruthMines.Results.SquarefulTriples.Classes
public import TruthMines.Results.SquarefulTriples.Surjective

/-!
# Counting the signed points by sectors

The only parameters off the two open quadrants are the two axes.
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Seed

variable {f : Form} (s : Seed f) {X : ℝ}

def samples (X : ℝ) := univ.sigma (s.sector X)

def sample (t : Σ _ : s.classes, ℕ × ℕ) := s.point (orient t.1.val.1 t.2)

lemma sample_inj (hX : 0 < X) : Set.InjOn s.sample ↑(s.samples X) := by
  rintro ⟨i,w⟩ hw ⟨j,v⟩ hv he
  obtain ⟨hw,hw',_⟩ := (s.mem_sector hX i w).mp (mem_sigma.mp hw).2
  obtain ⟨hv,hv',_⟩ := (s.mem_sector hX j v).mp (mem_sigma.mp hv).2
  have hd := s.injective (orient_canonical i.val.1 hw) (orient_canonical j.val.1 hv) he
  obtain ⟨h₁,rfl⟩ := orient_unique hw hv hd
  have hij : i = j := Subtype.ext (Prod.ext h₁ (hw'.symm.trans hv'))
  subst j
  rfl

lemma sample_lower (hX : 0 < X) : #(s.samples X) ≤ #(f.points X) := by
  apply card_le_card_of_injOn s.sample _ (s.sample_inj hX)
  rintro ⟨i,w⟩ hw
  obtain ⟨hw,hw',ht⟩ := (s.mem_sector hX i w).mp (mem_sigma.mp hw).2
  have hu := orient_canonical i.val.1 hw
  exact f.mem_points.mpr ⟨⟨s.point_value hu,s.point_pos hu,s.point_content hu,
    (s.class_spec i hw hw').1⟩,ht⟩

lemma sample_upper (hX : 0 < X) : #(f.points X) ≤ #(s.samples X) + 2 := by
  classical
  let a := s.point (1,0)
  let b := s.point (0,1)
  have he : f.points X ⊆ (s.samples X).image s.sample ∪ {a,b} := by
    intro p hp
    obtain ⟨⟨h,hz,hc,hd⟩,ht⟩ := f.mem_points.mp hp
    obtain ⟨u,hu,rfl⟩ := s.surjective h hz hc
    rcases split_direction hu with rfl|rfl|⟨j,w,hw,rfl⟩
    · exact mem_union_right _ (mem_insert_self _ _)
    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    let i : s.classes := ⟨(j,residue s.period w),mem_filter.mpr ⟨mem_univ _,w,hw,rfl,hd⟩⟩
    have hm : w ∈ s.sector X i := (s.mem_sector hX i w).mpr ⟨hw,rfl,ht⟩
    exact mem_union_left _ (mem_image.mpr ⟨⟨i,w⟩,mem_sigma.mpr ⟨mem_univ _,hm⟩,rfl⟩)
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
  exact card_le_two

lemma sample_card (X : ℝ) : #(s.samples X) = ∑ i : s.classes, #(s.sector X i) :=
  card_sigma _ _

end SquarefulTriples.Form.Seed
