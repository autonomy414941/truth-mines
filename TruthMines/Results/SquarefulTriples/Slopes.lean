module

public import TruthMines.Results.SquarefulTriples.FiberSum

/-!
# Primitive slopes cover each signed solution twice
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Form

@[ext]
structure Slope (f : Form) where
  roots : Roots f.cube
  chart : Bool
  w : Dir

namespace Slope

variable {f : Form} (h : f.Coprime) {X : ℝ} {a b : Slope f} {p : Coord}

def gcd (a : Slope f) := Int.gcd a.w.1 a.w.2

def point (a : Slope f) := liftCone h a.roots (py a.chart a.w)

def all (X : ℝ) : Set (Slope f) :=
  {a | mixedParity a.w ∧ f.Clear (a.roots.image h.cube (py a.chart a.w)) ∧
    f.height (point h a) ≤ X^4}

def prim (X : ℝ) := slice (all h X) gcd 1

lemma mem_prim : a ∈ prim h X ↔
    primitivePair a.w ∧ point h a ∈ f.points X := by
  rw [mem_points,point,valid_lift]
  constructor
  · rintro ⟨⟨hp,hc,ht⟩,hg⟩
    obtain ⟨he,hz,hu⟩ := py_primitive a.chart (w := a.w) ⟨hg,hp⟩
    exact ⟨⟨hg,hp⟩,⟨he,hz,hu,hc⟩,ht⟩
  · rintro ⟨⟨hg,hp⟩,⟨_,_,_,hc⟩,ht⟩
    exact ⟨⟨hp,hc,ht⟩,hg⟩

lemma onto (hp : p ∈ f.points X) : ∃ a : Slope f, a ∈ prim h X ∧ point h a = p := by
  obtain ⟨s,u,rfl⟩ := lift_onto h (f.mem_points.mp hp).1
  obtain ⟨he,hz,hn,_⟩ := (valid_lift h).mp (f.mem_points.mp hp).1
  obtain ⟨b,w,hw,rfl⟩ := Pyth.exists_py (u := u) ⟨he,hz,hn⟩
  exact ⟨⟨s,b,w⟩,(mem_prim h).mpr ⟨hw,hp⟩,rfl⟩

def opposite (a : Slope f) : Slope f := ⟨a.roots,a.chart,-a.w⟩

lemma opposite_point (a : Slope f) : point h a.opposite = point h a := by
  simp only [point,opposite,py_neg]

lemma opposite_prim (ha : a ∈ prim h X) : a.opposite ∈ prim h X := by
  rw [mem_prim] at ha ⊢
  rw [opposite_point]
  refine ⟨⟨?_,ha.1.2.neg⟩,ha.2⟩
  simpa only [opposite,Prod.fst_neg,Prod.snd_neg,Int.gcd,Int.natAbs_neg] using ha.1.1

lemma unique (ha : a ∈ prim h X) (hb : b ∈ prim h X) (he : point h a = point h b) :
    a = b ∨ a = b.opposite := by
  rw [mem_prim] at ha hb
  obtain ⟨hr,hu⟩ := lift_inj h (f.mem_points.mp ha.2).1 he
  obtain ⟨hc,hw|hw⟩ := py_unique ha.1.2 hb.1.2 hu
  · exact Or.inl (Slope.ext hr hc hw)
  · exact Or.inr (Slope.ext hr hc hw)

lemma count (X : ℝ) : (prim h X).Finite ∧ (prim h X).ncard = 2 * #(f.points X) := by
  apply two_slices (g := point h) (fun _ ha => ((mem_prim h).mp ha).2)
  intro p hp
  obtain ⟨a,ha,rfl⟩ := onto h hp
  refine ⟨a,a.opposite,fun he => ((mem_prim h).mp ha).1.2.ne_neg (congrArg w he),?_⟩
  ext b
  change b ∈ prim h X ∧ point h b = point h a ↔ b = a ∨ b = a.opposite
  constructor
  · exact fun ⟨hb,he⟩ => unique h hb ha he
  · rintro (rfl|rfl)
    · exact ⟨ha,rfl⟩
    · exact ⟨opposite_prim h ha,opposite_point h a⟩

end Slope
end SquarefulTriples.Form
