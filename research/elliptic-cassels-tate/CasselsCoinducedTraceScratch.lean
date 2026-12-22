import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

open CategoryTheory Rep Finset
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace CasselsCoinducedTraceScratch

variable {k G : Type} [CommRing k] [Group G]
variable (S : Subgroup G) (A : Rep k G)

abbrev V := Rep.coind S.subtype (Rep.res S.subtype A)

private theorem traceTerm_wellDefined (F : V S A) (a b : G)
    (h : a⁻¹*b ∈ S) :
    A.ρ a (F.val a⁻¹) = A.ρ b (F.val b⁻¹) := by
  let s : S := ⟨a⁻¹*b,h⟩
  have hb : b = a*s.val := by dsimp [s]; group
  have hi : (a*s.val)⁻¹ = (s⁻¹).val*a⁻¹ := by simp [mul_inv_rev]
  have hf : F.val ((s⁻¹).val*a⁻¹) = A.ρ (s⁻¹).val (F.val a⁻¹) :=
    F.prop s⁻¹ a⁻¹
  rw [hb,hi,hf,map_mul,Module.End.mul_apply]
  have hρ : A.ρ s.val (A.ρ (s⁻¹).val (F.val a⁻¹)) = F.val a⁻¹ := by
    rw [← Module.End.mul_apply,← map_mul]
    change A.ρ (s.val * s.val⁻¹) (F.val a⁻¹) = _
    rw [mul_inv_cancel,map_one]
    rfl
  rw [hρ]

/-- Weighted evaluation of a coinduced map on a right coset. -/
def traceTerm (F : V S A) : G ⧸ S → A :=
  Quotient.lift (fun a => A.ρ a (F.val a⁻¹))
    (fun a b h => traceTerm_wellDefined S A F a b (QuotientGroup.leftRel_apply.1 h))

theorem traceTerm_rep (F : V S A) (a : G) :
    traceTerm S A F (QuotientGroup.mk a) = A.ρ a (F.val a⁻¹) := rfl

theorem traceTerm_smul (F : V S A) (g : G) (q : G ⧸ S) :
    traceTerm S A ((V S A).ρ g F) (g • q) = A.ρ g (traceTerm S A F q) := by
  induction q using QuotientGroup.induction_on with
  | _ t =>
    change A.ρ (g*t) (F.val ((g*t)⁻¹*g)) = A.ρ g (A.ρ t (F.val t⁻¹))
    rw [show (g*t)⁻¹*g = t⁻¹ by group,map_mul,Module.End.mul_apply]

variable [Fintype (G ⧸ S)]

/-- The true trace from a coinduced restricted representation to the
original representation, summed over all actual right cosets. -/
def coindTrace : V S A ⟶ A :=
  Rep.ofHom ⟨{
    toFun F := ∑ q : G ⧸ S, traceTerm S A F q
    map_add' F F' := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      induction q using QuotientGroup.induction_on with | _ t =>
        change A.ρ t (F.val t⁻¹ + F'.val t⁻¹) = A.ρ t (F.val t⁻¹) + A.ρ t (F'.val t⁻¹)
        exact map_add _ _ _
    map_smul' r F := by
      simp only [RingHom.id_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro q _
      induction q using QuotientGroup.induction_on with | _ t =>
        change A.ρ t (r • F.val t⁻¹) = r • A.ρ t (F.val t⁻¹)
        exact map_smul _ _ _
  },fun g => by
    apply LinearMap.ext
    intro F
    change (∑ q : G ⧸ S, traceTerm S A ((V S A).ρ g F) q) =
      A.ρ g (∑ q : G ⧸ S, traceTerm S A F q)
    calc
      _ = ∑ q : G ⧸ S, traceTerm S A ((V S A).ρ g F) (g • q) :=
        (Fintype.sum_equiv ((MulAction.toPerm g : (G ⧸ S) ≃ G ⧸ S)) _ _ (fun _ => rfl)).symm
      _ = ∑ q : G ⧸ S, A.ρ g (traceTerm S A F q) :=
        Finset.sum_congr rfl (fun q _ => traceTerm_smul S A F g q)
      _ = _ := (map_sum _ _ _).symm
  ⟩

abbrev coindUnit : A ⟶ V S A :=
  Rep.resCoindToHom S.subtype A (Rep.res S.subtype A) (𝟙 _)

omit [Fintype (G ⧸ S)] in
theorem traceTerm_unit (a : A) (q : G ⧸ S) :
    traceTerm S A ((coindUnit S A).hom a) q = a := by
  induction q using QuotientGroup.induction_on with
  | _ t =>
    rw [traceTerm_rep,Rep.resCoindToHom_hom_apply_coe]
    change A.ρ t (A.ρ t⁻¹ a) = a
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

theorem coindUnit_trace (a : A) :
    (coindTrace S A).hom ((coindUnit S A).hom a) = (Fintype.card (G ⧸ S)) • a := by
  change (∑ q : G ⧸ S, traceTerm S A ((coindUnit S A).hom a) q) = _
  calc
    _ = ∑ _ : G ⧸ S, a := Finset.sum_congr rfl (fun q _ => traceTerm_unit S A a q)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ]

#print axioms coindUnit_trace

end CasselsCoinducedTraceScratch
