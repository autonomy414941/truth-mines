import CasselsBicharacterQuotientScratch
import Mathlib.GroupTheory.GroupAction.Quotient

set_option autoImplicit false
noncomputable section

namespace CasselsThetaQuotientSplitScratch

open CasselsBicharacterCoverScratch CasselsBicharacterQuotientScratch

variable {C A : Type} [CommGroup C] [CommGroup A] (e : A →* A →* C)

/-- The actual product commutator of the bicharacter cover. Its
specialization to the doubled level yields the power-two relation
between the doubled-level pairing and the descended pairing. -/
theorem cover_commutator (x y : BicharacterCover e) :
    x*y = scalar e (e x.point y.point / e y.point x.point) * (y*x) := by
  apply BicharacterCover.ext
  · change x.unit*y.unit*e x.point y.point =
      (e x.point y.point / e y.point x.point) * (y.unit*x.unit*e y.point x.point) *
        e 1 (y.point*x.point)
    have h := div_mul_cancel (e x.point y.point) (e y.point x.point)
    calc
      _ = (x.unit*y.unit)*((e x.point y.point / e y.point x.point) * e y.point x.point) := by
        rw [h]
      _ = _ := by simp [mul_assoc,mul_left_comm,mul_comm]
  · change x.point*y.point = 1*(y.point*x.point)
    simp [mul_comm]

variable (B : Subgroup A) [B.Normal]
variable (hB : ∀ a b : B, e a.val b.val = 1)
variable (hCenter : ∀ (a : B) (b : A), Commute a.val b)
variable (hSym : ∀ (a : B) (b : A), e a.val b = e b a.val)

/-- Identification of the commutator on the real quotient extension
with a descended pairing on the base, not with the undoubled
bicharacter on arbitrarily chosen lifts. -/
theorem quotient_commutator
    (pair : (A ⧸ B) →* (A ⧸ B) →* C)
    (hp : ∀ a b : A, e a b / e b a = pair (QuotientGroup.mk' B a) (QuotientGroup.mk' B b)) :
    letI := liftB_normal e B hB hCenter hSym
    ∀ u v : CoverQuotient e B hB,
      u*v = quotientScalar e B hB hCenter hSym
        (pair (quotientProjection e B hB hCenter hSym u)
          (quotientProjection e B hB hCenter hSym v)) * (v*u) := by
  let : (liftB e B hB).range.Normal := liftB_normal e B hB hCenter hSym
  intro u v
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
  let q := quotientMorphism e B hB hCenter hSym
  change q x*q y =
    q (scalar e (pair (QuotientGroup.mk' B x.point) (QuotientGroup.mk' B y.point))) *
      (q y*q x)
  rw [← map_mul,← map_mul q y x,← map_mul,← hp,cover_commutator]

variable {D P : Type} [Group D] [Group P]
variable (i : D →* A) (φ : D →* P) (q : D → C)
variable (h₀ : q 1 = 1) (h : ∀ a b, q (a*b) = q a * q b * e (i a) (i b))
variable (hK : ∀ z ∈ φ.ker, i z ∈ B ∧ q z = 1)

def quotientSection (hφ : Function.Surjective φ) :
    letI := liftB_normal e B hB hCenter hSym
    P →* CoverQuotient e B hB :=
  letI := liftB_normal e B hB hCenter hSym
  (refinementInQuotient e B hB hCenter hSym i φ q h₀ h hK).comp
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom

theorem quotientSection_on_lift (hφ : Function.Surjective φ) (z : D) :
    quotientSection e B hB hCenter hSym i φ q h₀ h hK hφ (φ z) =
      quotientMorphism e B hB hCenter hSym (liftRefinement e i q h₀ h z) := by
  let : (liftB e B hB).range.Normal := liftB_normal e B hB hCenter hSym
  let E := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  have he : E (QuotientGroup.mk' φ.ker z) = φ z := rfl
  change refinementInQuotient e B hB hCenter hSym i φ q h₀ h hK (E.symm (φ z)) = _
  rw [← he,E.symm_apply_apply] <;> rfl

/-- The descended hom really splits the extension along the given
embedded subgroup: it recovers the actual point there. -/
theorem quotientSection_projects (hφ : Function.Surjective φ) (j : P →* A ⧸ B)
    (hj : ∀ z, j (φ z) = QuotientGroup.mk' B (i z)) :
    let := liftB_normal e B hB hCenter hSym
    (quotientProjection e B hB hCenter hSym).comp
      (quotientSection e B hB hCenter hSym i φ q h₀ h hK hφ) = j := by
  let : (liftB e B hB).range.Normal := liftB_normal e B hB hCenter hSym
  ext x
  obtain ⟨z,rfl⟩ := hφ x
  change quotientProjection e B hB hCenter hSym
      (quotientSection e B hB hCenter hSym i φ q h₀ h hK hφ (φ z)) = j (φ z)
  rw [quotientSection_on_lift,hj] <;> rfl

section Equivariance

variable {G : Type} [Group G] [MulDistribMulAction G C] [MulDistribMulAction G A]
variable (hEquiv : ∀ (g : G) (a b : A), e (g • a) (g • b) = g • e a b)
variable (hStable : ∀ (g : G) (a : B), g • a.val ∈ B)

include hStable in
private theorem liftB_stable :
    letI := coverAction e hEquiv
    ∀ (g : G) (x : BicharacterCover e), x ∈ (liftB e B hB).range →
      g • x ∈ (liftB e B hB).range := by
  letI := coverAction e hEquiv
  rintro g _ ⟨a,rfl⟩
  refine ⟨⟨g • a.val,hStable g a⟩,BicharacterCover.ext ?_ rfl⟩
  change (1 : C) = g • 1
  exact (smul_one g).symm

/-- The original equivariant action descends to the genuine quotient
extension, using the standard quotient action. -/
def quotientMulAction :
    letI := liftB_normal e B hB hCenter hSym
    MulDistribMulAction G (CoverQuotient e B hB) := by
  letI := coverAction e hEquiv
  letI := liftB_normal e B hB hCenter hSym
  letI : MulAction.QuotientAction G (liftB e B hB).range :=
    ⟨fun g x y h => by
      rw [← smul_inv',← smul_mul']
      exact liftB_stable e B hB hEquiv hStable g (x⁻¹*y) h⟩
  refine { (inferInstance : MulAction G (CoverQuotient e B hB)) with
    smul_mul := ?_, smul_one := ?_ }
  · intro g
    change quotientMorphism e B hB hCenter hSym (g • (1 : BicharacterCover e)) = 1
    rw [smul_one,map_one]
  · intro g x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    change ((g • (a*b) : BicharacterCover e) : CoverQuotient e B hB) =
      ((g • a : BicharacterCover e) : CoverQuotient e B hB) *
        ((g • b : BicharacterCover e) : CoverQuotient e B hB)
    rw [smul_mul'] <;> rfl

variable [MulDistribMulAction G D] [MulDistribMulAction G P]

/-- Equivariance of the descended splitting follows from that of the
quadratic refinement and the two actual torsion maps. -/
theorem quotientSection_equivariant (hφ : Function.Surjective φ)
    (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    (hφG : ∀ (g : G) z, φ (g • z) = g • φ z)
    (hqG : ∀ (g : G) z, q (g • z) = g • q z) :
    letI := liftB_normal e B hB hCenter hSym
    letI := quotientMulAction e B hB hCenter hSym hEquiv hStable
    ∀ (g : G) (a : P),
      quotientSection e B hB hCenter hSym i φ q h₀ h hK hφ (g • a) =
        g • quotientSection e B hB hCenter hSym i φ q h₀ h hK hφ a := by
  letI := liftB_normal e B hB hCenter hSym
  letI := quotientMulAction e B hB hCenter hSym hEquiv hStable
  intro g a
  obtain ⟨z,rfl⟩ := hφ a
  rw [← hφG,quotientSection_on_lift,quotientSection_on_lift]
  apply congrArg (quotientMorphism e B hB hCenter hSym)
  exact BicharacterCover.ext (hqG g z) (hiG g z)

end Equivariance

#print axioms quotient_commutator
#print axioms quotientSection_on_lift
#print axioms quotientSection_projects
#print axioms quotientSection_equivariant

end CasselsThetaQuotientSplitScratch
