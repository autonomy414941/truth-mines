module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# A moving frame with no quadratic response to constant fields

On a retained vertex let h denote the square root of the incoming
n-link on a constant input. Conjugate each outgoing link by h. This
makes each diagonal a palindrome. The transverse sum becomes an
average of two opposite conjugations. The identities below include
normalization, with the caveat that at zero it is not a direction.
-/

@[expose] public section
namespace MidpointGauge
open scoped Quaternion
noncomputable section

def frame (h a : ℍ) := h*a*star h
def diag (h a : ℍ) := h*a*h
def total (h a : ℍ) := frame h a + frame (star h) a
def direction (a : ℍ) := ‖a‖⁻¹ • a

theorem plane (a h : ℍ) (hu : h * star h = 1) :
    frame h (a*(h*h)) = diag h a := by
  unfold frame diag
  calc
    _ = (h*a*h)*(h*star h) := by noncomm_ring
    _ = _ := by rw [hu,mul_one]

theorem pair (a h : ℍ) (hu : h * star h = 1) :
    frame h (a + frame (star (h*h)) a) = total h a := by
  simp only [frame,total,star_star,star_mul,mul_add,add_mul]
  congr 1
  calc
    _ = (h*star h)*(star h*a*h)*(h*star h) := by noncomm_ring
    _ = _ := by rw [hu,mul_one,one_mul]

theorem norm_frame (a h : ℍ) (hn : ‖h‖=1) :
    ‖frame h a‖ = ‖a‖ := by simp [frame,norm_mul,hn]

theorem normalized (a h : ℍ) (hu : h * star h = 1) (hn : ‖h‖=1) :
    frame h (direction (a + frame (star (h*h)) a)) = direction (total h a) := by
  rw [← pair a h hu]
  generalize a + frame (star (h*h)) a = b
  unfold direction
  rw [norm_frame _ _ hn]
  simp only [frame,mul_smul_comm,smul_mul_assoc]

theorem diagReverse (a h : ℍ) : diag (star h) (star a) = star (diag h a) := by
  simp [diag,mul_assoc]

theorem totalReverse (a h : ℍ) : total (star h) (star a) = star (total h a) := by
  simp [total,frame,mul_assoc,add_comm]

theorem directionReverse (a h : ℍ) :
    direction (total (star h) (star a)) = star (direction (total h a)) := by
  rw [totalReverse]
  simp [direction]

/-- The palindromic second-order word for a constant input in
    exponential coordinates is one half of the square of its velocity. -/
theorem quadratic (x y : ℍ) :
    y*y + x*x + y*y + 2*(y*x) + 2*(y*y) + 2*(x*y) =
    (y+x+y)*(y+x+y) := by
  noncomm_ring

end
end MidpointGauge

