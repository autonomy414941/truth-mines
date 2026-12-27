module


public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The five quadrics of |5[O]|. Variables have order 1, x, y, x², xy. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Projection.Quintic
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

abbrev Five (R : Type*) := R × R × R × R × R

def upper (a b c d e : R) :=
  (W.a₄ * b + W.a₆ * a, W.a₂ * b + d, -e, c,
   -(W.a₃*a + W.a₁*b + c), d, -b, -b, a, (0:R))

/-- Signed principal four-row Pfaffians of the alternating matrix given
by its strict upper triangle in lexicographic order. -/
def pf : R × R × R × R × R × R × R × R × R × R → Five R
  | (u,v,w,x,y,z,i,j,k,l) =>
     (y*l-z*k+i*j, -v*l+w*k-x*j, u*l-w*i+x*z, -u*k+v*i-x*y, u*j-v*z+w*y)

def quads (a b c d e : R) : Five R :=
  (b^2-a*d, b*c-a*e, c*d-b*e,
   c^2+W.a₁*b*c+W.a₃*a*c-b*(d+W.a₂*b)-W.a₄*a*b-W.a₆*a^2,
   c*e+W.a₁*b*e+W.a₃*a*e-d*(d+W.a₂*b)-W.a₄*b^2-W.a₆*a*b)

theorem pf_upper (a b c d e : R) : pf (upper W a b c d e) = quads W a b c d e := by
  simp only [pf, upper, quads, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem scaling (t a b c d e : R) :
    quads W (t*a) (t*b) (t*c) (t*d) (t*e) = t^2 • quads W a b c d e := by
  simp only [quads, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem affine (x y d e : R) : quads W 1 x y d e = 0 ↔
    d = x^2 ∧ e = x*y ∧ W.toAffine.Equation x y := by
  rw [Affine.equation_iff]
  simp only [quads, toAffine, Prod.mk_eq_zero, one_mul, one_pow, mul_one]
  constructor
  · rintro ⟨h₀,h₁,_,h,_⟩
    rw [sub_eq_zero] at h₀ h₁
    refine ⟨h₀.symm,h₁.symm,?_⟩
    subst d
    linear_combination h
  · rintro ⟨rfl,rfl,h⟩
    refine ⟨sub_self _,sub_self _,?_,?_,?_⟩
    · ring
    · linear_combination h
    · linear_combination x*h

variable {K : Type*} [Field K] (E : WeierstrassCurve K)

theorem infinity (b c d e : K) :
    quads E 0 b c d e = 0 ↔ b=0 ∧ c=0 ∧ d=0 := by
  simp only [quads, Prod.mk_eq_zero, zero_mul, mul_zero, sub_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
  constructor
  · rintro ⟨hb,_,_,hc,hd⟩
    have : b = 0 := by simpa using hb
    subst b
    simp at hc
    subst c
    simp at hd
    exact ⟨rfl,rfl,hd⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp

def Cone (E : WeierstrassCurve K) :=
  {v : Five K // v ≠ 0 ∧ quads E v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 = 0}

abbrev Fib (E : WeierstrassCurve K) := {v : K × K // E.toAffine.Equation v.1 v.2}

def scale (E : WeierstrassCurve K) : Kˣ × Option (Fib E) → Cone E
  | (u, none) =>
    ⟨(0,0,0,0,u), by simp [Prod.mk_eq_zero, u.ne_zero], (infinity ..).mpr ⟨rfl,rfl,rfl⟩⟩
  | (u,some ⟨⟨x,y⟩,h⟩) =>
    ⟨(u,(u:K)*x,(u:K)*y,(u:K)*x^2,(u:K)*(x*y)), by simp [Prod.mk_eq_zero, u.ne_zero],by
      have h₁ := scaling E (u:K) 1 x y (x^2) (x*y)
      rw [(affine ..).mpr ⟨rfl,rfl,h⟩, smul_zero,mul_one] at h₁
      exact h₁⟩

theorem scale_bijective : Function.Bijective (scale E) := by
  constructor
  · rintro ⟨u,_|⟨⟨x,y⟩,h⟩⟩ ⟨v,_|⟨⟨a,b⟩,k⟩⟩ he
    · have hu : u = v := Units.ext (congrArg (fun t : Cone E ↦ t.val.2.2.2.2) he)
      rw [hu]
    · exact (v.ne_zero (congrArg (fun t : Cone E ↦ t.val.1) he.symm)).elim
    · exact (u.ne_zero (congrArg (fun t : Cone E ↦ t.val.1) he)).elim
    · have hu : u = v := Units.ext (congrArg (fun t : Cone E ↦ t.val.1) he)
      subst v
      have ha : x=a := mul_left_cancel₀ u.ne_zero (congrArg (fun t : Cone E ↦ t.val.2.1) he)
      have hb : y=b := mul_left_cancel₀ u.ne_zero (congrArg (fun t : Cone E ↦ t.val.2.2.1) he)
      subst a b
      rfl
  · rintro ⟨⟨a,b,c,d,e⟩,hn,h⟩
    change quads E a b c d e = 0 at h
    by_cases ha : a = 0
    · subst a
      obtain ⟨rfl,rfl,rfl⟩ := (infinity ..).mp h
      have he : e ≠ 0 := fun hh ↦ hn (by rw [hh]; rfl)
      exact ⟨(Units.mk0 e he, none),rfl⟩
    have hm (x : K) : a * (x/a) = x := by field_simp
    have ht := scaling E a 1 (b/a) (c/a) (d/a) (e/a)
    rw [mul_one,hm,hm,hm,hm,h] at ht
    have hq : quads E 1 (b/a) (c/a) (d/a) (e/a) = 0 :=
      (smul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero 2 ha)
    obtain ⟨hd,he,hp⟩ := (affine ..).mp hq
    refine ⟨(Units.mk0 a ha,some ⟨(b/a,c/a),hp⟩),Subtype.ext ?_⟩
    change (a,a*(b/a),a*(c/a),a*(b/a)^2,a*(b/a*(c/a))) = (a,b,c,d,e)
    rw [←hd,←he,hm,hm,hm,hm]

theorem card_cone [E.IsElliptic] :
    Nat.card (Cone E) = (Nat.card K - 1) * Nat.card E.toAffine.Point := by
  let e := Equiv.ofBijective _ (scale_bijective E)
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_units, Nat.card_congr (Affine.pointEquiv E)]
  rfl

end Projection.Quintic
