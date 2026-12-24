module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.MirrorLift

/-!
# Bidisk coordinates with diagonal the original conic

These identities fix the sign of the imaginary transverse axis
and the cross term for the Hermitian positivity computation.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tilt

open scoped ComplexConjugate

def aSize (u : ℂ) := (29+12*u)/10
def bSize (u : ℂ) := (31+28*u)/10

def α (u : ℝ) := (↑(Real.sqrt ((29+12*u)/10)) : ℂ)⁻¹
def β (u : ℝ) := Complex.I*(↑(Real.sqrt ((31+28*u)/10)) : ℂ)⁻¹

variable {u : ℝ}

theorem alpha_unit (hu : 1 < u) : aSize u * α u ^ 2 = 1 := by
  have h : 0 < (29+12*u)/10 := by positivity
  unfold α aSize
  rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt h.le]
  push_cast
  apply mul_inv_cancel₀
  exact_mod_cast h.ne'

theorem beta_unit (hu : 1 < u) : bSize u * β u ^ 2 = -1 := by
  have h : 0 < (31+28*u)/10 := by positivity
  unfold β bSize
  rw [mul_pow,Complex.I_sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt h.le]
  push_cast
  rw [neg_one_mul,mul_neg,mul_inv_cancel₀]
  exact_mod_cast h.ne'

theorem alpha_ne (hu : 1 < u) : α u ≠ 0 := by
  intro h
  simpa [h] using alpha_unit hu

theorem beta_ne (hu : 1 < u) : β u ≠ 0 := by
  intro h
  simpa [h] using beta_unit hu

def radial (u : ℝ) (l r : ℂ) := α u * (l+r) - β u * (l-r)
def signAxis (u : ℝ) (l r : ℂ) := c (u:ℂ) * radial u l r + β u * (l-r)

theorem diagonal {l r : ℂ} (hu : 1 < u) :
    signAxis u l r = c (u:ℂ)*radial u l r ↔ l = r := by
  simp [signAxis,beta_ne hu,sub_eq_zero]

theorem coordinate_pair {v : ℂ} (h : v^2 = v+1) (s d S D : ℂ) :
    along v * (s-d)*(S-D) + across v * (c v*(s-d)+d)*(c v*(S-D)+D) =
      aSize v*s*S + bSize v*d*D := by
  unfold along across c aSize bSize
  grind

theorem signed_pair (hu : u^2 = u+1) (hp : 1 < u) (l r L R : ℂ) :
    along (u:ℂ) * radial u l r * radial u L R +
    across (u:ℂ) * signAxis u l r * signAxis u L R = 2*(l*R+r*L) := by
  have hh : (u:ℂ)^2 = u+1 := by exact_mod_cast hu
  unfold signAxis radial
  rw [coordinate_pair hh]
  linear_combination (l+r)*(L+R)*alpha_unit hp + (l-r)*(L-R)*beta_unit hp

theorem product_chart (hu : u^2 = u+1) (hp : 1 < u) (l r : ℂ) :
    correction (u:ℂ) (radial u l r) (signAxis u l r) = l*r := by
  unfold correction
  linear_combination (signed_pair hu hp l r l r)/4

theorem signed_conj (u : ℝ) (l r : ℂ) :
    conj (radial u l r) = radial u (conj r) (conj l) ∧
    conj (signAxis u l r) = signAxis u (conj r) (conj l) := by
  simp only [signAxis,radial,α,β,c,map_mul,map_sub,map_add,map_div₀,map_ofNat,
    map_inv₀,Complex.conj_ofReal,Complex.conj_I]
  constructor <;> ring

end Tilt

end Bend

end

end TruthMines.ElevenTwist
