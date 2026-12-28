module

public import TruthMines.Results.SquarefulTriples.CubicPoints

/-!
# One parametrization of the conic for each choice of local roots
-/

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Roots

variable {f : Form} (s : Roots f) (h : f.Coprime)

structure Basis where
  p : Coord
  q : Coord
  r : Coord
  iso : (s.lattice h).Standard p q r
  pos : 0 < r.z

def basisOf : Basis s h :=
  Classical.choice (by
    obtain ⟨p,q,r,hi,hp⟩ := (s.lattice h).standard
    exact ⟨⟨p,q,r,hi,hp⟩⟩)

def image : Coord → Coord :=
  (s.basisOf h).p.act (s.basisOf h).q (s.basisOf h).r

def yRow : Coord := (s.basisOf h).p.rowY (s.basisOf h).q (s.basisOf h).r

def zRow : Coord := (s.basisOf h).p.rowZ (s.basisOf h).q (s.basisOf h).r

lemma image_y (u : Coord) : (s.image h u).y = (s.yRow h).dot u := Coord.act_y _ _ _ _

lemma image_z (u : Coord) : (s.image h u).z = (s.zRow h).dot u := Coord.act_z _ _ _ _

lemma norm_y : (s.yRow h).cone = (f.a : ℤ)*f.c := (s.basisOf h).iso.norm_y

lemma norm_z : (s.zRow h).cone = -(f.a : ℤ)*f.b := (s.basisOf h).iso.norm_z

lemma positive : 0 < (s.zRow h).z := (s.basisOf h).pos

lemma image_mem (u : Coord) : s.mem (s.image h u) :=
  (s.basisOf h).iso.toFrame.mem_act u

lemma image_onto {v : Coord} (hv : s.mem v) : ∃ u, s.image h u = v :=
  (s.basisOf h).iso.onto hv

lemma image_inj : Function.Injective (s.image h) := (s.basisOf h).iso.inj

lemma image_scale (d : ℤ) (u : Coord) :
    s.image h (u.scale d) = (s.image h u).scale d := Coord.act_scale _ _ _ _ _

lemma row_units : (∃ u, (s.zRow h).dot u = 1) ∧ (∃ u, (s.yRow h).dot u = f.a) := by
  obtain ⟨_,q,r,_,hq,hr,_,hy,hz⟩ := s.basis h
  obtain ⟨u,hu⟩ := s.image_onto h hr
  obtain ⟨v,hv⟩ := s.image_onto h hq
  exact ⟨⟨u,by rw [← s.image_z,hu,hz]⟩,⟨v,by rw [← s.image_y,hv,hy]⟩⟩

end SquarefulTriples.Form.Roots

namespace SquarefulTriples.Form

variable {f : Form} (h : f.Coprime) {s t : Roots f.cube} {u v : Coord}

def liftCone (s : Roots f.cube) (u : Coord) := f.expand (s.image h.cube u)

lemma valid_lift :
    f.Valid (liftCone h s u) ↔
      u.cone = 0 ∧ 0 < u.z ∧ u.content = 1 ∧ f.Clear (s.image h.cube u) := by
  rw [liftCone,valid_expand h]
  have hi := (s.basisOf h.cube).iso
  have he : f.cube.value (s.image h.cube u) = 0 ↔ u.cone = 0 := by
    rw [Roots.image,hi.isometry,mul_eq_zero,or_iff_right f.cube.index_pos.ne']
  rw [he,and_congr_right_iff]
  intro hu
  rw [Roots.image,hi.positive (s.basisOf h.cube).pos hu,← clear_cube (f := f)]
  by_cases hv : f.cube.Clear (s.image h.cube u)
  · rw [hi.content_eq hv]
  · have he' : ¬f.cube.Clear ((s.basisOf h.cube).p.act (s.basisOf h.cube).q
        (s.basisOf h.cube).r u) := hv
    simp only [he',and_false]

lemma lift_onto {p : Coord} (hp : f.Valid p) :
    ∃ (s : Roots f.cube) (u : Coord), liftCone h s u = p := by
  obtain ⟨v,rfl⟩ := expand_onto hp.2.2.2
  obtain ⟨s,hs⟩ := (expand_clear hp).exists_root ((value_expand f v).symm.trans hp.1)
  obtain ⟨u,hu⟩ := s.image_onto h.cube hs
  exact ⟨s,u,congrArg f.expand hu⟩

lemma lift_inj (hp : f.Valid (liftCone h s u)) (he : liftCone h s u = liftCone h t v) :
    s = t ∧ u = v := by
  have hx := f.expand_inj he
  have hst := (expand_clear hp).unique (s.image_mem h.cube u)
    (show t.mem (s.image h.cube u) by rw [hx]; exact t.image_mem _ _)
  subst t
  exact ⟨rfl,s.image_inj _ hx⟩

end SquarefulTriples.Form
