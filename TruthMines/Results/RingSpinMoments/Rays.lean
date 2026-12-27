module

public import TruthMines.Results.RingSpinMoments.Stabilizer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel

/-! Covariant Taylor conditions along real rays extend to complex directions. -/
@[expose] public noncomputable section
open Matrix Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev Potential := Axis → MatFn

def atPoint (p : Point) : MatFn →ₐ[ℂ] Mat := (value p).mapMatrix

def vector (x : Point) : Vec := fun i => x i

def along (A : Potential) (n : Vec) : MatFn := ∑ i, n i • A i

/-- On the ray p = s x the physical connection t A pulls back to −A(x) ds. -/
def ray (A : Potential) (n : Vec) : MatFn →ₗ[ℂ] MatFn where
  toFun M := (dir n).toLinearMap.mapMatrix M + M * along A n - along A n * M
  map_add' M N := by rw [map_add, add_mul, mul_add]; abel
  map_smul' a M := by rw [map_smul, smul_mul_assoc, mul_smul_comm, RingHom.id_apply,
    smul_sub, smul_add]

lemma along_affine (A : Potential) (x y : Vec) (a : ℂ) :
    along A (x + a • y) = along A x + a • along A y := by
  simp only [along, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

lemma ray_affine (A : Potential) (x y : Vec) (a : ℂ) (M : MatFn) :
    ray A (x + a • y) M = ray A x M + a • ray A y M := by
  have h : (dir (x + a • y)).toLinearMap.mapMatrix M =
      (dir x).toLinearMap.mapMatrix M + a • (dir y).toLinearMap.mapMatrix M := by
    apply Matrix.ext
    intro i j
    change dir (x + a • y) (M i j) = dir x (M i j) + a • dir y (M i j)
    simp only [dir_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  change (dir (x + a • y)).toLinearMap.mapMatrix M + M * along A (x + a • y) -
      along A (x + a • y) * M = (dir x).toLinearMap.mapMatrix M +
        M * along A x - along A x * M + a • ((dir y).toLinearMap.mapMatrix M +
          M * along A y - along A y * M)
  rw [h, along_affine, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
  abel

lemma ray_polynomial (A : Potential) (x y : Vec) (L : MatFn →ₗ[ℂ] ℂ)
    (k : ℕ) (M : MatFn) : ∃ p : ℂ[X], ∀ a : ℂ,
      L ((ray A (x + a • y))^[k] M) = p.eval a := by
  induction k generalizing L with
  | zero => exact ⟨C (L M), fun a => by simp⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (L.comp (ray A x))
    obtain ⟨q,hq⟩ := ih (L.comp (ray A y))
    refine ⟨p + X*q, fun a => ?_⟩
    rw [Function.iterate_succ_apply', ray_affine, map_add, map_smul, smul_eq_mul,
      eval_add, eval_mul, eval_X, ← hp a, ← hq a]
    rfl

/-- All radial covariant derivatives at the inversion point preserve the same line. -/
def RayTest (A : Potential) (n v : Vec) (M : MatFn) : Prop :=
  ∀ k : ℕ, atPoint 0 ((ray A n)^[k] M) ∈ stab v

lemma RayTest.next {A : Potential} {n v : Vec} {M : MatFn} (h : RayTest A n v M) :
    RayTest A n v (ray A n M) := by
  intro k
  simpa only [Function.iterate_succ_apply] using h (k+1)

lemma ray_complex {A : Potential} {v : Vec} {M : MatFn}
    (h : ∀ x : Point, RayTest A (vector x) v M) (n : Vec) : RayTest A n v M := by
  intro k
  apply stab_iff.mpr
  intro i j
  let x := realPart n
  let y := imagPart n
  let L := (wedge v i j).comp (atPoint 0).toLinearMap
  obtain ⟨p,hp⟩ := ray_polynomial A (vector x) (vector y) L k M
  have hz : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨a,rfl⟩
    have he : vector x + (a : ℂ) • vector y = vector (x + a • y) := by
      ext1 l
      simp [vector]
    change p.eval (a : ℂ) = 0
    rw [← hp, he]
    exact stab_iff.mp (h (x+a • y) k) i j
  have hc : vector x + Complex.I • vector y = n := by
    funext l
    change (↑(n l).re : ℂ) + Complex.I * ↑(n l).im = n l
    rw [mul_comm, Complex.re_add_im]
  have hf := hp Complex.I
  rw [hz, hc, eval_zero] at hf
  exact hf

end Kelvin

end TruthMines.Results.RingSpinMoments
