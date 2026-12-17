module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section

namespace TruthMines.MUBAngles

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The usual unbiasedness equations for a family of complex orthonormal bases. -/
def MutuallyUnbiased {I : Type*} (B : I → OrthonormalBasis (Fin d) ℂ E) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, (d : ℝ) * ‖⟪B i a, B j b⟫_ℂ‖^2 = 1

/-- The normalized three-point Bargmann invariant. When the three pairwise
transition probabilities are 1/d, this is a phase independent of representatives. -/
def phase (d : ℕ) (x y z : E) : ℂ :=
  (Real.sqrt d : ℂ)^3 * ⟪x,y⟫_ℂ * ⟪y,z⟫_ℂ * ⟪z,x⟫_ℂ

abbrev RayIndex (d : ℕ) := Fin d × Fin d

namespace Marked

variable (B : Fin d → OrthonormalBasis (Fin d) ℂ E) (x : E)

def ray (i : RayIndex d) : E := B i.1 i.2

def q (d : ℕ) : ℂ := Real.sqrt d

theorem q_sq (d : ℕ) : q d ^ 2 = (d : ℂ) := by
  rw [q, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem q_ne (hd : 0 < d) : q d ≠ 0 := by
  intro he
  exact (show (d : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne') (by rw [← q_sq, he]; norm_num)

lemma normalized {y z : E} (h : (d : ℝ) * ‖⟪y,z⟫_ℂ‖^2 = 1) :
    (q d * ⟪y,z⟫_ℂ) * (q d * ⟪z,y⟫_ℂ) = 1 := by
  rw [mul_mul_mul_comm, ← sq, q_sq, ← inner_conj_symm z y, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, h,
    Complex.ofReal_one]

def gram (i j : RayIndex d) :=
  (q d * ⟪x,ray B i⟫_ℂ) * ⟪ray B i,ray B j⟫_ℂ * (q d * ⟪ray B j,x⟫_ℂ)

def angles (i j : RayIndex d) :=
  if i.1 = j.1 then (0 : ℂ) else phase d x (ray B i) (ray B j)

lemma sum_resolution (y z : E) :
    ∑ i : RayIndex d, ⟪y,ray B i⟫_ℂ * ⟪ray B i,z⟫_ℂ = (d : ℂ) * ⟪y,z⟫_ℂ := by
  rw [Fintype.sum_prod_type]
  simp only [ray, OrthonormalBasis.sum_inner_mul_inner, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {B x}
variable (hx : ∀ i a, (d : ℝ) * ‖⟪x,B i a⟫_ℂ‖^2 = 1)
include hx

lemma gram_tight (i j : RayIndex d) :
    ∑ k, gram B x i k * gram B x k j = d * gram B x i j := by
  have he (k : RayIndex d) :
      gram B x i k * gram B x k j = (q d * ⟪x,ray B i⟫_ℂ) *
        (⟪ray B i,ray B k⟫_ℂ * ⟪ray B k,ray B j⟫_ℂ) * (q d * ⟪ray B j,x⟫_ℂ) := by
    have hu : (q d * ⟪x,ray B k⟫_ℂ) * (q d * ⟪ray B k,x⟫_ℂ) = 1 :=
      normalized (hx k.1 k.2)
    unfold gram
    linear_combination (q d * ⟪x,ray B i⟫_ℂ * ⟪ray B i,ray B k⟫_ℂ *
      ⟪ray B k,ray B j⟫_ℂ * (q d * ⟪ray B j,x⟫_ℂ)) * hu
  simp only [he, ← Finset.sum_mul, ← Finset.mul_sum, sum_resolution]
  unfold gram
  ring

lemma gram_rows (i : RayIndex d) : ∑ k, gram B x i k = (d : ℂ) := by
  have he (k : RayIndex d) : gram B x i k =
      (q d * ⟪x,ray B i⟫_ℂ) * (⟪ray B i,ray B k⟫_ℂ * ⟪ray B k,x⟫_ℂ) * q d := by
    unfold gram
    ring
  have hu : (q d * ⟪x,ray B i⟫_ℂ) * (q d * ⟪ray B i,x⟫_ℂ) = 1 :=
    normalized (hx i.1 i.2)
  simp only [he, ← Finset.sum_mul, ← Finset.mul_sum, sum_resolution]
  linear_combination (d : ℂ) * hu


lemma same_block {i j : RayIndex d} (he : i.1 = j.1) :
    gram B x i j = if i = j then 1 else 0 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  change i = j at he
  subst j
  by_cases hab : a = b
  · subst b
    simpa only [gram, ray, OrthonormalBasis.inner_eq_ite, ite_true, mul_one]
      using normalized (hx i a)
  simp [gram, ray, hab]

lemma opposite_edge (hu : MutuallyUnbiased B) {i j : RayIndex d} (hne : i.1 ≠ j.1) :
    angles B x i j * angles B x j i = 1 := by
  let y := ray B i
  let z := ray B j
  have hxy : (q d * ⟪x,y⟫_ℂ) * (q d * ⟪y,x⟫_ℂ) = 1 := normalized (hx i.1 i.2)
  have hxz : (q d * ⟪x,z⟫_ℂ) * (q d * ⟪z,x⟫_ℂ) = 1 := normalized (hx j.1 j.2)
  have hyz : (q d * ⟪y,z⟫_ℂ) * (q d * ⟪z,y⟫_ℂ) = 1 :=
    normalized (hu i.1 j.1 hne i.2 j.2)
  simp only [angles, ite_eq_right hne, ite_eq_right (Ne.symm hne)]
  calc
    phase d x y z * phase d x z y =
        ((q d * ⟪x,y⟫_ℂ) * (q d * ⟪y,x⟫_ℂ)) *
        ((q d * ⟪x,z⟫_ℂ) * (q d * ⟪z,x⟫_ℂ)) *
        ((q d * ⟪y,z⟫_ℂ) * (q d * ⟪z,y⟫_ℂ)) := by unfold phase q; ring
    _ = _ := by rw [hxy,hxz,hyz,one_mul,one_mul]

end Marked

end TruthMines.MUBAngles
