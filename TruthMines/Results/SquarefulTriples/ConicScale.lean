module

public import TruthMines.Results.SquarefulTriples.ForbiddenLines

/-!
# The minimum height before imposing local or primitive conditions

A lower bound for all integral points on the cubic-coefficient conic
transfers to every lattice used in the sieve, with the same scale.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {R X : ℝ}

def Minimum (f : Form) (R : ℝ) :=
  ∀ v : Coord, f.cube.value v = 0 → 0 < v.z → R^4 ≤ f.cube.height v

lemma minimum_one (f : Form) : f.Minimum 1 := by
  intro v _ hv
  have hc : 1 ≤ (f.cube.c : ℝ) := by exact_mod_cast f.cube.hc
  have hz : 1 ≤ (v.z : ℝ) := by exact_mod_cast (show 1 ≤ v.z by omega)
  rw [height,one_pow]
  exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hz)

namespace Slope

variable (h : f.Coprime) (s : Roots f.cube) (b : Bool)

lemma image_value (w : Dir) : f.cube.value (s.image h.cube (py b w)) = 0 := by
  rw [Roots.image,(s.basisOf h.cube).iso.isometry,py_cone,mul_zero]

lemma image_positive (w : Dir) (hw : w ≠ 0) : 0 < (s.image h.cube (py b w)).z := by
  rw [Roots.image,(s.basisOf h.cube).iso.positive (s.basisOf h.cube).pos (py_cone b w)]
  change 0 < w.1^2+w.2^2
  by_cases hx : w.1 = 0
  · have hy : w.2 ≠ 0 := fun hy => hw (Prod.ext hx hy)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

def quad : Grid.Quad where
  a := ((s.zRow h.cube).turn b).z + ((s.zRow h.cube).turn b).x
  b := ((s.zRow h.cube).turn b).y
  c := ((s.zRow h.cube).turn b).z - ((s.zRow h.cube).turn b).x
  pos w hw := by
    have := image_positive h s b w hw
    rwa [s.image_z,Coord.dot_py] at this

lemma quad_eq (w : Dir) : (quad h s b).val w = (s.image h.cube (py b w)).z := by
  rw [s.image_z,Coord.dot_py]
  rfl

lemma quad_height (w : Dir) :
    f.cube.height (s.image h.cube (py b w)) =
      (√(f.cube.c : ℝ) * (quad h s b).val w)^2 := by
  rw [height,mul_pow,Real.sq_sqrt (by positivity),quad_eq]

lemma quad_short (hm : f.Minimum R) : (quad h s b).Short √(f.cube.c : ℝ) R := by
  intro w hw
  have he := hm _ (image_value h s b w) (image_positive h s b w hw)
  have hn := (quad h s b).nonneg w
  rw [quad_height,show R^4 = (R^2)^2 by ring,sq_le_sq₀ (by positivity) (by positivity)] at he
  exact he

lemma domain_iff (w : Dir) :
    w ∈ domain h s b X ↔ allowed h s b w ∧ √(f.cube.c : ℝ)*(quad h s b).val w ≤ X^2 := by
  have hn := (quad h s b).nonneg w
  simp only [domain,all,point,liftCone,allowed,Set.mem_ofPred,height_expand]
  rw [quad_height,show X^4 = (X^2)^2 by ring,sq_le_sq₀ (by positivity) (by positivity)]
  exact and_assoc.symm

end Slope
end SquarefulTriples.Form
