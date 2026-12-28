module

public import TruthMines.Results.SquarefulTriples.Sectors
public import TruthMines.Results.SquarefulTriples.PrimitiveDensity

/-!
# Admissible residue classes in each open quadrant

A single representative determines the normalization, the prescribed
divisibilities, and therefore the ellipse radius for the entire class.
-/

open Finset TruthMines.Core.NumberTheory.Campana.Form

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Seed

variable {f : Form} (s : Seed f)

def classes : Finset (Bool × ClassPair s.period) := by
  classical
  exact univ.filter fun i => ∃ w, PositivePair w ∧ residue s.period w = i.2 ∧
    f.divisible (s.point (orient i.1 w))

lemma card_classes : #s.classes ≤ 2*s.period^2 := by
  classical
  simpa only [card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card,sq] using
    (show #s.classes ≤ #(univ : Finset (Bool × ClassPair s.period)) from
      card_le_card (subset_univ _))

lemma represented (i : s.classes) : ∃ w, PositivePair w ∧ residue s.period w = i.val.2 ∧
    f.divisible (s.point (orient i.val.1 w)) := by
  classical
  exact (mem_filter.mp i.property).2

def rep (i : s.classes) : ℕ × ℕ := (s.represented i).choose

lemma rep_spec (i : s.classes) :
    PositivePair (s.rep i) ∧ residue s.period (s.rep i) = i.val.2 ∧
    f.divisible (s.point (orient i.val.1 (s.rep i))) := (s.represented i).choose_spec

lemma class_coprime (i : s.classes) : IsCoprime i.val.2.1 i.val.2.2 := by
  obtain ⟨hw,he,_⟩ := s.rep_spec i
  rw [← he]
  exact residue_coprime hw

def size (i : s.classes) := s.radius (orient i.val.1 (s.rep i))

lemma size_pos (i : s.classes) : 0 < s.size i :=
  s.radius_pos (orient_canonical _ (s.rep_spec i).1)

lemma size_bound (i : s.classes) : (s.size i)^2 ≤ s.bound :=
  s.radius_bound (orient_canonical _ (s.rep_spec i).1)

lemma class_spec (i : s.classes) {w : ℕ × ℕ} (hw : PositivePair w)
    (he : residue s.period w = i.val.2) :
    f.divisible (s.point (orient i.val.1 w)) ∧ s.radius (orient i.val.1 w) = s.size i := by
  obtain ⟨hr,hr',hd⟩ := s.rep_spec i
  have hc := orient_class s i.val.1 (he.trans hr'.symm)
  exact ⟨(s.same_divisible (orient_canonical _ hw) (orient_canonical _ hr) hc).mpr hd,
    s.same_radius (orient_canonical _ hw) (orient_canonical _ hr) hc⟩

def sector (X : ℝ) (i : s.classes) := f.primitive (s.size i * X) i.val.2

lemma mem_sector {X : ℝ} (hX : 0 < X) (i : s.classes) (w : ℕ × ℕ) :
    w ∈ s.sector X i ↔ PositivePair w ∧ residue s.period w = i.val.2 ∧
      f.height (s.point (orient i.val.1 w)) ≤ X^4 := by
  rw [sector,primitive,mem_filter,cell,mem_filter,f.mem_disc (mul_pos (s.size_pos i) hX).le]
  have h (hw : PositivePair w) (he : residue s.period w = i.val.2) :
      f.height (s.point (orient i.val.1 w)) ≤ X^4 ↔ (f.quad w.1 w.2 : ℝ) ≤ (s.size i*X)^2 := by
    rw [s.height_le (orient_canonical _ hw),orient_quad,(s.class_spec i hw he).2]
    norm_cast
  constructor
  · rintro ⟨⟨⟨h₁,h₂,h₃⟩,he⟩,hp⟩
    exact ⟨⟨h₂,h₃,hp⟩,he,(h ⟨h₂,h₃,hp⟩ he).mpr h₁⟩
  · rintro ⟨hw,he,h₁⟩
    exact ⟨⟨⟨(h hw he).mp h₁,hw.1,hw.2.1⟩,he⟩,hw.2.2⟩

end SquarefulTriples.Form.Seed
