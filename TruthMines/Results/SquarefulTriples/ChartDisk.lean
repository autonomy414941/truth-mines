module

public import TruthMines.Results.SquarefulTriples.BinaryDisk
public import TruthMines.Results.SquarefulTriples.SlopeLimit

/-!
# The archimedean contribution for each parametrization

Swapping the first two coordinates leaves the row norm unchanged.
Consequently the two parity charts have the same area, independent
of both the choice of local roots and the integral orthogonal frame.
-/

open Filter Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

namespace Coord

def turn (l : Coord) (b : Bool) : Coord := if b then ⟨l.y,l.x,l.z⟩ else l

lemma turn_cone (l : Coord) (b : Bool) : (l.turn b).cone = l.cone := by
  cases b <;> simp [turn,cone,add_comm]

lemma turn_z (l : Coord) (b : Bool) : (l.turn b).z = l.z := by
  cases b <;> rfl

lemma dot_py (l : Coord) (b : Bool) (w : Dir) :
    l.dot (py b w) = ((l.turn b).z+(l.turn b).x)*w.1^2 +
      2*(l.turn b).y*w.1*w.2 + ((l.turn b).z-(l.turn b).x)*w.2^2 := by
  cases b <;> simp [dot,py,turn] <;> ring

lemma dot_real (l : Coord) (b : Bool) (w : Dir) :
    (l.dot (py b w) : ℝ) = Planar.binary
      ((l.turn b).z + ((l.turn b).x : ℝ)) (l.turn b).y
      ((l.turn b).z - ((l.turn b).x : ℝ)) w := by
  rw [dot_py,Planar.binary]
  push_cast
  rfl

end Coord

namespace Form.Slope

variable {f : Form} (h : f.Coprime) (s : Roots f.cube) (b : Bool)

def allowed (w : Dir) := mixedParity w ∧ f.Clear (s.image h.cube (py b w))

def domain (X : ℝ) := {w : Dir | (⟨s,b,w⟩ : Slope f) ∈ all h X}

theorem domain_limit {m : ℕ} {δ : ℝ} (hm : 0 < m)
    (hp : ModDensity m (allowed h s b) δ) :
    Tendsto (fun n : ℕ => ((domain h s b n).ncard : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (δ * (π / √((f.weight : ℝ)^3)))) := by
  let l := (s.zRow h.cube).turn b
  have he : l.x^2 + l.y^2 - l.z^2 = -(f.cube.a : ℤ)*f.cube.b :=
    (Coord.turn_cone _ b).trans (s.norm_z _)
  have hz : 0 < l.z := by rw [show l.z = _ from Coord.turn_z _ b]; exact s.positive _
  have ha := f.cube.ha
  have hb := f.cube.hb
  have hc := f.cube.hc
  have hD : 0 < (f.cube.a : ℤ)*f.cube.b := by positivity
  have hx : 0 < l.z + l.x := by
    by_contra! hle
    nlinarith [sq_nonneg l.y]
  have hdet : (l.z + (l.x : ℝ)) * (l.z - (l.x : ℝ)) - (l.y : ℝ)^2 =
      (f.cube.a : ℝ)*f.cube.b := by
    exact_mod_cast (show (l.z+l.x)*(l.z-l.x)-l.y^2 = (f.cube.a : ℤ)*f.cube.b by
      linear_combination -he)
  have ht := Planar.binary_limit hm hp (Nat.cast_pos (α := ℝ) |>.mpr hc)
    (by exact_mod_cast hx) (by exact_mod_cast hD) hdet
  have hwt : (f.cube.a : ℝ)*f.cube.b*f.cube.c = (f.weight : ℝ)^3 := by
    simp [cube,TruthMines.Core.NumberTheory.Campana.Form.weight,mul_pow]
  rw [hwt] at ht
  apply ht.congr'
  filter_upwards with n
  have hw : domain h s b n = {w : Dir | allowed h s b w ∧ (f.cube.c : ℝ) *
      (Planar.binary (l.z + (l.x : ℝ)) l.y (l.z - (l.x : ℝ)) w)^2 ≤ (n : ℝ)^4} := by
    ext w
    simp only [domain,all,point,liftCone,allowed,Set.mem_ofPred_eq,height_expand]
    unfold height
    rw [s.image_z,Coord.dot_real]
    exact and_assoc.symm
  rw [hw]

end Form.Slope
end SquarefulTriples
