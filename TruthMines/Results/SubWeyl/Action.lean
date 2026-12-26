module

public import TruthMines.Results.SubWeyl.Absolute

/-!
# Multiplication by a real quadratic unit

We use the inverse unit on the lattice, so that the first real
coordinate is divided by u. The second coordinate may change sign.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set

structure UnitAction (d u : ℝ) where
  perm : Points ≃ Points
  fst : ∀ z, line d (perm z) = line d z/u
  snd : ∀ z, |line (-d) (perm z)| = |u*line (-d) z|

def multBy (D : ℕ) (a b : ℤ) (z : Points) : Points :=
  (a*z.1 + (D:ℤ)*b*z.2,b*z.1+a*z.2)

def unitPerm (D : ℕ) (a b : ℤ) (h : |a^2 - (D:ℤ)*b^2| = 1) :
    Points ≃ Points where
  toFun := multBy D ((a^2-(D:ℤ)*b^2)*a) (-((a^2-(D:ℤ)*b^2)*b))
  invFun := multBy D a b
  left_inv := by
    intro z
    have e : (a^2-(D:ℤ)*b^2)^2 = 1 := by rw [← sq_abs,h,one_pow]
    apply Prod.ext
    · simp only [multBy]
      linear_combination z.1 * e
    · simp only [multBy]
      linear_combination z.2 * e
  right_inv := by
    intro z
    have e : (a^2-(D:ℤ)*b^2)^2 = 1 := by rw [← sq_abs,h,one_pow]
    apply Prod.ext
    · simp only [multBy]
      linear_combination z.1 * e
    · simp only [multBy]
      linear_combination z.2 * e

def quadraticAction (D : ℕ) (a b : ℤ) (h : |a^2 - (D:ℤ)*b^2| = 1)
    (hu : 1 < (a:ℝ)+b*√D) : UnitAction √D ((a:ℝ)+b*√D) where
  perm := unitPerm D a b h
  fst z := by
    have hr : line √D (multBy D a b ((unitPerm D a b h) z)) = line √D z :=
      congrArg (line √D) ((unitPerm D a b h).symm_apply_apply z)
    rw [eq_div_iff (zero_lt_one.trans hu).ne',← hr]
    generalize (unitPerm D a b h) z = w
    simp only [line,AddMonoidHom.coe_mk,ZeroHom.coe_mk,multBy]
    push_cast
    linear_combination (b:ℝ)*w.2 * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D)
  snd z := by
    let r := a^2-(D:ℤ)*b^2
    have hr : |(r:ℝ)| = 1 := by exact_mod_cast h
    have he : line (-√D) (unitPerm D a b h z) =
        (r:ℝ)*(((a:ℝ)+b*√D)*line (-√D) z) := by
      change line (-√D) (multBy D (r*a) (-(r*b)) z) = _
      simp only [line,AddMonoidHom.coe_mk,ZeroHom.coe_mk,multBy]
      push_cast
      linear_combination (r:ℝ)*b*z.2 * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D)
    rw [he,abs_mul,hr,one_mul]

variable (A : Angle) {u : ℝ} (hu : 1 < u) (e : UnitAction A.d u)

include hu in
theorem weight_invariant (j : ℤ) (s : ℂ) (z : Points) :
    unitWeight A.d u j s (e.perm z) = unitWeight A.d u j s z := by
  have hp := zero_lt_one.trans hu
  rw [unitWeight,unitWeight,e.fst,absPower_congr _ (e.snd z)]
  by_cases hz : z = 0
  · simp [hz]
  have hx : line A.d z ≠ 0 := by
    intro h
    have := A.sep z hz
    norm_num [h] at this
  have hy : line (-A.d) z ≠ 0 := by
    intro h
    have := A.sep z hz
    norm_num [h] at this
  rw [absPower_div _ hx hp.ne',absPower_mul _ hp.ne' hy,same_ratio hu]
  have h := absPower_ne (second u j s) u
  field_simp


end TruthMines.Results.SubWeyl
