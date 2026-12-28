module

public import TruthMines.Results.SphericalPoints.BadReduction
public import Mathlib.Algebra.Field.ZMod

/-!
# A finite set of admissible residue classes
-/

@[expose] public section

noncomputable section

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f : Chart s e}
variable {u v : ℤ × ℤ} {x y : Slot → ℤ}

lemma Lift.primitive_of_congruent (h : Lift f u y) (hx : Primitive s e x)
    (hc : ∀ i, x i ≡ y i [ZMOD (f.bad.natAbs : ℤ)]) : Primitive s e y := by
  rw [Primitive, Int.isCoprime_iff_gcd_eq_one]
  by_contra ht
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht
  let : Fact p.Prime := ⟨hp⟩
  have ha := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _)
  have hb := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right _ _)
  have he := h.bad_zero (K := ZMod p) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hb)
  have hd' := Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  have hz (i : Slot) : summand s e x i ≡ summand s e y i [ZMOD (p : ℤ)] :=
    ((hc i).of_dvd hd').pow (s.p i) |>.mul_left (e.A i)
  have hh := IsCoprime.map hx (Int.castRingHom (ZMod p))
  have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((hz .a).dvd_iff.mpr ha)
  have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((hz .b).dvd_iff.mpr hb)
  exact hh.ne_zero_or_ne_zero.elim (fun h => h h₁) (fun h => h h₂)

namespace Chart

def period (f : Chart s e) := denom s * s.m * f.bad.natAbs

lemma period_pos (f : Chart s e) : 0 < f.period :=
  Nat.mul_pos (Nat.mul_pos (denom_pos s) s.mpos) (Int.natAbs_pos.mpr f.bad_ne)

instance (f : Chart s e) : NeZero f.period := ⟨f.period_pos.ne'⟩

abbrev Class (f : Chart s e) := ZMod f.period × ZMod f.period

def residue (f : Chart s e) (u : ℤ × ℤ) : f.Class := liftVec (ZMod f.period) u

def Allowed (f : Chart s e) (z : f.Class) : Prop :=
  ∃ (u : ℤ × ℤ) (x : Slot → ℤ), f.residue u = z ∧ Lift f u x ∧ Primitive s e x

lemma Allowed.coprime {z : f.Class} (hz : f.Allowed z) : IsCoprime z.1 z.2 := by
  obtain ⟨u,x,rfl,hu,_⟩ := hz
  exact hu.primitive.map (Int.castRingHom (ZMod f.period))

theorem Allowed.lift (hz : f.Allowed (f.residue v)) (hv : IsCoprime v.1 v.2) :
    ∃ x, Lift f v x ∧ Primitive s e x := by
  obtain ⟨u,y,he,hu,hy⟩ := hz
  obtain ⟨x,hx,hc⟩ := hu.congruent f.bad.natAbs hv he
  exact ⟨x,hx,hx.primitive_of_congruent hy hc⟩

end Chart

end SphericalPoints
