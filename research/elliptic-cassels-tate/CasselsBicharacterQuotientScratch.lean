import CasselsBicharacterCoverScratch
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsBicharacterQuotientScratch

open CasselsBicharacterCoverScratch

variable {C A : Type} [CommGroup C] [Group A] (e : A →* A →* C)
variable (B : Subgroup A) [B.Normal]
variable (hB : ∀ a b : B, e a.val b.val = 1)
variable (hCenter : ∀ (a : B) (b : A), Commute a.val b)
variable (hSym : ∀ (a : B) (b : A), e a.val b = e b a.val)

def liftB : B →* BicharacterCover e :=
  liftRefinement e B.subtype (fun _ => 1) rfl (fun a b => by simp [hB a b])

@[simp] theorem liftB_def (b : B) :
    liftB e B hB b = ⟨1,b.val⟩ := rfl

include hCenter hSym in
theorem liftB_normal : (liftB e B hB).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨a,rfl⟩
  apply Subgroup.mem_center_iff.2
  intro x
  exact (liftRefinement_commute e B.subtype (fun _ => 1) rfl
    (fun a b => by simp [hB a b]) hCenter hSym a x).eq.symm

/-- The quotient extension is the concrete twisted group modulo
the actual central image of the lower torsion subgroup. -/
abbrev CoverQuotient := BicharacterCover e ⧸ (liftB e B hB).range

abbrev quotientMorphism :
    letI := liftB_normal e B hB hCenter hSym
    BicharacterCover e →* CoverQuotient e B hB :=
  letI := liftB_normal e B hB hCenter hSym
  QuotientGroup.mk' (liftB e B hB).range

abbrev quotientScalar :
    letI := liftB_normal e B hB hCenter hSym
    C →* CoverQuotient e B hB :=
  letI := liftB_normal e B hB hCenter hSym
  (quotientMorphism e B hB hCenter hSym).comp (scalar e)

def quotientProjection :
    letI := liftB_normal e B hB hCenter hSym
    CoverQuotient e B hB →* A ⧸ B :=
  letI := liftB_normal e B hB hCenter hSym
  QuotientGroup.lift _ ((QuotientGroup.mk' B).comp (projection e)) (by
    rintro _ ⟨b,rfl⟩
    exact (QuotientGroup.eq_one_iff b.val).2 b.prop)

theorem quotientScalar_injective :
    Function.Injective (quotientScalar e B hB hCenter hSym) := by
  letI := liftB_normal e B hB hCenter hSym
  apply (MonoidHom.ker_eq_bot_iff _).1
  apply eq_bot_iff.2
  intro a ha
  have hm : scalar e a ∈ (liftB e B hB).range := (QuotientGroup.eq_one_iff _).1 ha
  obtain ⟨b,hb⟩ := hm
  exact Subgroup.mem_bot.2 (congrArg BicharacterCover.unit hb).symm

def quotientExtension :
    letI := liftB_normal e B hB hCenter hSym
    GroupExtension C (CoverQuotient e B hB) (A ⧸ B) := by
  letI := liftB_normal e B hB hCenter hSym
  let f := quotientMorphism e B hB hCenter hSym
  let q := quotientProjection e B hB hCenter hSym
  refine ⟨quotientScalar e B hB hCenter hSym, q,
    quotientScalar_injective e B hB hCenter hSym, ?_, ?_⟩
  · ext u
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
    constructor
    · rintro ⟨a,h⟩
      have hq := congrArg q h
      change (1 : A ⧸ B) = q (f x) at hq
      exact MonoidHom.mem_ker.2 hq.symm
    · intro h
      have hp : (QuotientGroup.mk' B (projection e x)) = 1 := h
      let b : B := ⟨x.point,(QuotientGroup.eq_one_iff x.point).1 hp⟩
      have hx : scalar e x.unit * liftB e B hB b = x := by
        apply BicharacterCover.ext
        · change x.unit*1*e 1 x.point = x.unit
          simp
        · exact one_mul _
      have hf : f (liftB e B hB b) = 1 :=
        (QuotientGroup.eq_one_iff _).2 ⟨b,rfl⟩
      refine ⟨x.unit,?_⟩
      change f (scalar e x.unit) = f x
      calc
        _ = f (scalar e x.unit * liftB e B hB b) := by rw [map_mul,hf,mul_one]
        _ = _ := congrArg f hx
  · intro u
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨f (⟨1,x⟩ : BicharacterCover e),rfl⟩

/-- A quadratic refinement trivial on the kernel of the point lift
descends to a map on the lower genuine quotient. -/
def refinementInQuotient {D P : Type} [Group D] [Group P]
    (i : D →* A) (φ : D →* P) (q : D → C)
    (h₀ : q 1 = 1) (h : ∀ a b, q (a*b) = q a * q b * e (i a) (i b))
    (hK : ∀ z ∈ φ.ker, i z ∈ B ∧ q z = 1) :
    letI := liftB_normal e B hB hCenter hSym
    D ⧸ φ.ker →* CoverQuotient e B hB := by
  letI := liftB_normal e B hB hCenter hSym
  refine QuotientGroup.lift _ ((quotientMorphism e B hB hCenter hSym).comp
    (liftRefinement e i q h₀ h)) ?_
  intro z hz
  have hp := hK z hz
  apply (QuotientGroup.eq_one_iff _).2
  exact ⟨⟨i z,hp.1⟩,BicharacterCover.ext hp.2.symm rfl⟩

#print axioms liftB_normal
#print axioms quotientExtension
#print axioms refinementInQuotient

end CasselsBicharacterQuotientScratch
