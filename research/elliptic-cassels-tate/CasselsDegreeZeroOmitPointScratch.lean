import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
noncomputable section

namespace CasselsDegreeZeroOmitPointScratch

open scoped Classical

variable {A : Type} (a : A)

/-- The degree of an integral finite divisor is the sum of its coefficients. -/
def degree (A : Type) : (A →₀ ℤ) →+ ℤ :=
  (Finsupp.linearCombination ℤ (fun _ : A => (1 : ℤ))).toAddMonoidHom

@[simp]
theorem degree_single (x : A) (n : ℤ) : degree A (Finsupp.single x n) = n := by
  change Finsupp.linearCombination ℤ (fun _ : A => (1 : ℤ)) (Finsupp.single x n) = n
  rw [Finsupp.linearCombination_single]
  exact zsmul_one _

@[simp]
theorem degree_apply (D : A →₀ ℤ) : degree A D = ∑ x ∈ D.support, D x := by
  simp [degree,Finsupp.linearCombination_apply,Finsupp.sum]

theorem degree_mapDomain {B : Type} (g : A → B) (D : A →₀ ℤ) :
    degree B (Finsupp.mapDomain g D) = degree A D := by
  have h : (degree B).comp (Finsupp.mapDomain.addMonoidHom g) = degree A := by
    apply Finsupp.addHom_ext
    intro x n
    change degree B (Finsupp.mapDomain g (Finsupp.single x n)) = _
    rw [Finsupp.mapDomain_single,degree_single,degree_single]
  exact DFunLike.congr_fun h D

local notation "Away" => {x : A // x ≠ a}

def restrictAway : (degree A).ker →+ (Away →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom (f := fun x : Away => x.val)
    Subtype.val_injective).comp (degree A).ker.subtype

@[simp]
theorem restrictAway_apply (D : (degree A).ker) (x : Away) :
    restrictAway a D x = D.val x.val := rfl

private def embedAway : (Away →₀ ℤ) →+ (A →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun x : Away => x.val)

private theorem degree_embedAway (D : Away →₀ ℤ) : degree A (embedAway a D) = degree Away D := by
  have h : (degree A).comp (embedAway a) = degree Away := by
    apply Finsupp.addHom_ext
    intro x n
    change degree A (Finsupp.mapDomain Subtype.val (Finsupp.single x n)) = _
    rw [Finsupp.mapDomain_single,degree_single,degree_single]
  exact DFunLike.congr_fun h D

private theorem embedAway_apply (D : Away →₀ ℤ) (x : Away) : embedAway a D x.val = D x := by
  change Finsupp.mapDomain (Function.Embedding.subtype (fun y : A => y ≠ a)) D x.val = D x
  rw [← Finsupp.embDomain_eq_mapDomain (Function.Embedding.subtype (fun y : A => y ≠ a))]
  exact Finsupp.embDomain_apply_self ..

private def extendAway (D : Away →₀ ℤ) : (degree A).ker := by
  refine ⟨embedAway a D + Finsupp.single a (-(degree Away D)),?_⟩
  change degree A (embedAway a D + Finsupp.single a (-(degree Away D))) = 0
  rw [map_add,degree_embedAway,degree_single,add_neg_cancel]

private theorem restrictAway_extendAway (D : Away →₀ ℤ) :
    restrictAway a (extendAway a D) = D := by
  ext x
  rw [restrictAway_apply]
  change (embedAway a D + Finsupp.single a (-(degree Away D))) x.val = D x
  rw [Finsupp.add_apply,embedAway_apply,Finsupp.single_eq_of_ne x.prop,add_zero]

private theorem restrictAway_surjective : Function.Surjective (restrictAway a) :=
  fun D => ⟨extendAway a D, restrictAway_extendAway a D⟩

private theorem restrictAway_injective : Function.Injective (restrictAway a) := by
  intro D E h
  have hd : D.val-E.val = Finsupp.single a (D.val a-E.val a) := by
    ext x
    by_cases hx : x = a
    · subst x
      simp
    · have hh := congrArg (fun U : Away →₀ ℤ => U ⟨x,hx⟩) h
      simp only [restrictAway_apply] at hh
      rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne hx,sub_eq_zero.mpr hh]
  have hp := congrArg (degree A) hd
  rw [map_sub,D.prop,E.prop,degree_single,sub_self] at hp
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [hd,← hp,Finsupp.single_zero]

/-- A degree-zero divisor on all points is uniquely determined by its
restriction to the complement of one point. The omitted coefficient is
the negative sum of the other coefficients. -/
def degreeZeroOmitPointEquiv : (degree A).ker ≃+ (Away →₀ ℤ) :=
  AddEquiv.ofBijective (restrictAway a) ⟨restrictAway_injective a,restrictAway_surjective a⟩

theorem omitted_eq_neg_degree (D : (degree A).ker) :
    D.val a = -degree Away (restrictAway a D) := by
  let E := extendAway a (restrictAway a D)
  have h : E = D := restrictAway_injective a (restrictAway_extendAway a _)
  rw [← h]
  change (embedAway a (restrictAway a D) + Finsupp.single a (-(degree Away (restrictAway a D)))) a =
    -(degree Away (restrictAway a E))
  rw [show restrictAway a E = restrictAway a D from restrictAway_extendAway a _,
    Finsupp.add_apply,Finsupp.single_eq_same]
  have he : embedAway a (restrictAway a D) a = 0 := by
    change Finsupp.mapDomain (Function.Embedding.subtype (fun x : A => x ≠ a))
      (restrictAway a D) a = 0
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨⟨x,hx⟩,hxa⟩; exact hx hxa)
  rw [he,zero_add]

#print axioms degreeZeroOmitPointEquiv

end CasselsDegreeZeroOmitPointScratch
