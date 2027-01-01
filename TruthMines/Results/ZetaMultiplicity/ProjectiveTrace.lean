module

public import TruthMines.Results.ZetaMultiplicity.Tetrahedral
public import TruthMines.Results.ZetaMultiplicity.TwoTori
import all TruthMines.Results.ZetaMultiplicity.Density
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Trace Classes and Affine Subgroups of Odd PGL₂

Projective affine subgroups, trace fibers, norm-one tori, trace classes and averages, projective square map, commutative complements, tetrahedral rotation, reflections, and affine orders.
-/

@[expose] public noncomputable section
/-!
## Monotonicity and a formula for the loss to a Frobenius kernel

If a commutative subgroup normalizes a given subgroup, adjoining
it cannot increase the order in the corresponding fixed field.
-/

section

open Subgroup
open scoped Classical Pointwise

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {C U : Subgroup G}

omit [Finite G] in
theorem adjoin_commutes [IsMulCommutative C] (hn : C ≤ normalizer U)
    (x y : ↥(U ⊔ C : Subgroup G)) : (x.val * y.val) / (y.val * x.val) ∈ U := by
  revert x y
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left _ _ hn] at hx hy
  obtain ⟨a,ha,c,hc,rfl⟩ := hx
  obtain ⟨b,hb,d,hd,rfl⟩ := hy
  have he : c*d = d*c :=
    congrArg Subtype.val (mul_comm' (⟨c,hc⟩ : C) ⟨d,hd⟩)
  have he' : ∀ a b c d : G, (a*c)*(b*d) = a*(c*b*c⁻¹)*(c*d) := by
    intros
    group
  change (a*c)*(b*d)/((b*d)*(a*c)) ∈ U
  rw [he', he' b, he, mul_div_mul_right_eq_div]
  exact U.div_mem (U.mul_mem ha ((mem_normalizer_iff.mp (hn hc) _).mp hb))
    (U.mul_mem hb ((mem_normalizer_iff.mp (hn hd) _).mp ha))

include hρ

theorem adjoin_intermediate [IsMulCommutative C] (hn : C ≤ normalizer U)
    {J : Subgroup G} (hl : U ≤ J) (hr : J ≤ U ⊔ C) (s : ℂ) :
    multiplicity (subfield ρ (U ⊔ C)) s ≤ multiplicity (subfield ρ J) s := by
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
  apply hv.abelian hr
  exact fun x y => hl (adjoin_commutes hn x y)

theorem adjoin_le [IsMulCommutative C] (hn : C ≤ normalizer U) (s : ℂ) :
    multiplicity (subfield ρ (U ⊔ C)) s ≤ multiplicity (subfield ρ U) s :=
  adjoin_intermediate ρ hρ hn le_rfl le_sup_left s

end TruthMines.ZetaMultiplicity

end

/-!
## An affine subgroup of the projective general linear group

The projective classes of diag(a,1) act on the translations with
multiplier a. This supplies a complement of order q − 1 even in
odd characteristic.
-/

section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

variable (F) in
abbrev embed : PSL(2,F) →* PGL(2,F) := ProjectiveSpecialLinearGroup.toPGL

theorem embed_injective : Function.Injective (embed F) :=
  ProjectiveSpecialLinearGroup.toPGL_injective

variable (F) in
def additive : Subgroup PGL(2,F) := (U F).map (embed F)

def dilateGL (a : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F),0;0,1] (by simp)

variable (F) in
def dilate : Fˣ →* PGL(2,F) where
  toFun a := ProjGenLinGroup.mk (dilateGL a)
  map_one' := by
    refine (congrArg ProjGenLinGroup.mk ?_).trans ProjGenLinGroup.mk_one
    apply GeneralLinearGroup.ext
    intro i j
    change !![((1 : Fˣ) : F), 0;0,1] i j = (1 : Matrix (Fin 2) (Fin 2) F) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' := by
    intro a b
    rw [← map_mul]
    apply congrArg
    apply GeneralLinearGroup.ext
    intro i j
    change !![((a*b : Fˣ) : F),0;0,1] i j =
      (!![(a : F),0;0,1] * !![(b : F),0;0,1]) i j
    fin_cases i <;> fin_cases j <;> simp

theorem dilate_tr (a : Fˣ) (b : F) :
    dilate F a * embed F (tr b) = embed F (tr ((a : F)*b)) * dilate F a := by
  change ProjGenLinGroup.mk (dilateGL a) * ProjGenLinGroup.mk
    (SpecialLinearGroup.toGL (upper 1 b)) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (upper 1 ((a : F)*b))) * ProjGenLinGroup.mk (dilateGL a)
  rw [← map_mul, ← map_mul]
  apply congrArg
  apply GeneralLinearGroup.ext
  intro i j
  change (!![(a : F),0;0,1] * (upper 1 b).val) i j =
    ((upper 1 ((a : F)*b)).val * !![(a : F),0;0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem dilate_injective : Function.Injective (dilate F) := by
  intro a b he
  have ht := dilate_tr a 1
  rw [he, dilate_tr, mul_one, mul_one] at ht
  exact Units.ext (tr_injective (embed_injective (mul_right_cancel ht).symm))

theorem mem_additive {z : PGL(2,F)} :
    z ∈ additive F ↔ ∃ x : F, embed F (tr x) = z := by
  constructor
  · rintro ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨tr x,(trEquiv F x).property,rfl⟩

theorem dilate_pair : FrobeniusPair (dilate F).range (additive F) := by
  have act {a : Fˣ} {z : PGL(2,F)} (hz : z ∈ additive F) :
      dilate F a * z * (dilate F a)⁻¹ ∈ additive F := by
    obtain ⟨x,rfl⟩ := mem_additive.mp hz
    rw [dilate_tr,mul_inv_cancel_right]
    exact mem_additive.mpr ⟨_,rfl⟩
  constructor
  · rintro _ ⟨a,rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    refine ⟨act,fun hz => ?_⟩
    simpa [mul_assoc] using act (a := a⁻¹) hz
  · rintro _ z ⟨a,rfl⟩ hn hz he
    obtain ⟨x,rfl⟩ := mem_additive.mp hz
    rw [dilate_tr] at he
    have hax := tr_injective (embed_injective (mul_right_cancel he))
    by_cases hx : x = 0
    · rw [hx,tr_zero,map_one]
    · have ha : a = 1 := Units.ext (mul_right_cancel₀ hx (hax.trans (one_mul _).symm))
      exact (hn (ha ▸ map_one _)).elim

variable [Fintype F]

theorem card_dilate : Nat.card (dilate F).range = Fintype.card F - 1 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective dilate_injective).toEquiv,
    Nat.card_units,Nat.card_eq_fintype_card]

theorem card_additive : Nat.card (additive F) = Fintype.card F := by
  rw [additive,Subgroup.card_map_of_injective embed_injective,card_translations_image]

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Propagation through the tetrahedral group

The order at each involution dominates that at the rotation. This uses the order relation among the four group, its
extension, and the subgroup generated by the rotation.
-/

section

open Finset Subgroup
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

theorem involution_transport {G : Type*} [Group G] [Fintype G]
    {j : G} (hj : j*j = 1) (hn : j ≠ 1) (g : G) :
    fixed g ⊥ + transporters g j = 2 * fixed g (zpowers j) := by
  have ho : orderOf j = 2 := orderOf_eq_prime (by rw [sq,hj]) hn
  have ht := sum_transporters g (zpowers j)
  rw [Odd.Frame.cyclic_sum ho, Fin.sum_univ_two, Nat.card_zpowers, ho] at ht
  change transporters g (j^0) + transporters g (j^1) = _ at ht
  rwa [pow_zero,pow_one,transporters_one] at ht

namespace Odd.Frame

variable {G : Type} [Group G] [Fintype G] {x y r : G} (h : Frame x y r)

include h

theorem rotation_relation :
    ∃ V : Subgroup G, zpowers r ≤ normalizer V ∧
      (∀ g : G, 1 * fixed g ⊥ + 2 * fixed g V =
        3 * fixed g (zpowers x) + 0 * fixed g ⊥) ∧
      ∀ g : G, 3 * fixed g (zpowers r) + 1 * fixed g V =
        1 * fixed g ⊥ + 3 * fixed g (V ⊔ zpowers r) := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  obtain ⟨V,hV,_,_,hn,hvsum⟩ := h.klein_kernel
  refine ⟨V,hn,fun g => ?_,fun g => ?_⟩
  · have he := involution_transport h.square h.nontrivial g
    have hu := hvsum g
    rw [transporters_one] at hu
    omega
  have he := h.class_sum.2 g
  have hu := hvsum g
  have hc := sum_transporters g (zpowers r)
  rw [tetra, hV, ← transporters_conj g hy, transporters_one] at he
  rw [transporters_one] at hu
  rw [cyclic_sum h.order, Fin.sum_univ_three, Nat.card_zpowers, h.order] at hc
  change transporters g (r^0) + transporters g (r^1) + transporters g (r^2) = _ at hc
  rw [pow_zero,pow_one,transporters_one] at hc
  omega

variable {M : Type} [Field M] [NumberField M] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ in
theorem rotation_le (s : ℂ) :
    multiplicity (subfield ρ (zpowers r)) s ≤ multiplicity (subfield ρ (zpowers x)) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · obtain ⟨V,hn,hh,he⟩ := h.rotation_relation
    have hi := adjoin_le ρ hρ hn s
    have hk := order_identity ρ hρ ⊥ V (zpowers x) ⊥ 1 2 3 0 hh s
    have hm := order_identity ρ hρ (zpowers r) V ⊥ (V ⊔ zpowers r) 3 1 1 3 he s
    simp only [multiplicity, ite_eq_left hs, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      one_mul,zero_mul,add_zero] at hi hk hm ⊢
    omega
  · simp [multiplicity, hs]

end Odd.Frame
end TruthMines.ZetaMultiplicity

end

/-!
## Comparing the reflection with the torus of square dilations

Conjugation by all dilations fuses the outside coset for the
square torus. This gives a parity constraint even when the torus
has even order.
-/

section

open Matrix Finset Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Fintype G] [Field M] [NumberField M]

theorem reflection_difference (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) (hc : ∀ c ∈ C, IsConj (c*j) j) (s : ℂ) :
    ∃ D : Subgroup G, multiplicity (subfield ρ D) s ≤ multiplicity (subfield ρ C) s ∧
      2 * multiplicity (subfield ρ D) s + multiplicity (subfield ρ ⊥) s =
        2 * multiplicity (subfield ρ (zpowers j)) s + multiplicity (subfield ρ C) s := by
  obtain ⟨D,_,hle,hcard,he⟩ := reflection_extension hj C hn hi hc
  refine ⟨D,quadratic_fixed ρ hρ hle hcard s,?_⟩
  have hj' : j ≠ 1 := fun e => hn (e ▸ C.one_mem)
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have hh := order_identity ρ hρ D ⊥ (zpowers j) C 2 1 2 1 (fun g => by
      rw [he, ← involution_transport hj hj']
      omega) s
    simpa only [multiplicity, ite_eq_left hs, Nat.cast_ofNat, Nat.cast_one, one_mul] using hh
  · simp [multiplicity, hs]

namespace Odd

open Split

variable {F : Type} [Field F]

variable (F) in
def squareTorus : Subgroup PGL(2,F) := (T F).map (embed F)

variable (F) in
def weyl : PGL(2,F) := embed F (proj F (J F))

theorem weyl_square : weyl F * weyl F = 1 := by
  rw [weyl,← map_mul,proj_J_mul,map_one]

theorem weyl_ne : weyl F ≠ 1 :=
  fun h => proj_J_ne_one (embed_injective (h.trans (map_one _).symm))

theorem mem_squareTorus {g : PGL(2,F)} :
    g ∈ squareTorus F ↔ ∃ a : Fˣ, embed F (diagHom F a) = g := by
  rw [squareTorus,← diag_range]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem weyl_outside : weyl F ∉ squareTorus F := by
  intro he
  obtain ⟨a,ha⟩ := mem_squareTorus.mp he
  replace ha : proj F (upper a 0) = proj F (J F) := embed_injective ha
  rcases proj_eq_iff.mp ha with e | e
  · exact a.ne_zero (congrArg (fun m : SL(2,F) => m 0 0) e)
  · apply a.ne_zero
    exact (show (a : F) = -(0 : F) from congrArg (fun m : SL(2,F) => m 0 0) e).trans neg_zero

theorem weyl_inverts (g : PGL(2,F)) (hg : g ∈ squareTorus F) :
    weyl F * g = g⁻¹ * weyl F := by
  obtain ⟨a,rfl⟩ := mem_squareTorus.mp hg
  rw [weyl,← map_inv,← map_inv,← map_mul,← map_mul]
  change embed F (proj F (J F) * proj F (upper a 0)) =
    embed F (proj F (upper a⁻¹ 0) * proj F (J F))
  have he : J F = anti 1 := by apply Subtype.ext; simp [J, form, anti]
  rw [← map_mul, ← map_mul, he, anti_upper, upper_anti, one_mul, mul_one]

theorem weyl_conjugate (g : PGL(2,F)) (hg : g ∈ squareTorus F) :
    IsConj (g * weyl F) (weyl F) := by
  obtain ⟨a,rfl⟩ := mem_squareTorus.mp hg
  refine IsConj.symm ⟨toUnits (dilate F a),?_⟩
  change ProjGenLinGroup.mk (dilateGL a) * ProjGenLinGroup.mk (SpecialLinearGroup.toGL (J F)) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (upper a 0)) *
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL (J F)) * ProjGenLinGroup.mk (dilateGL a)
  rw [← map_mul, ← map_mul, ← map_mul]
  apply congrArg
  apply GeneralLinearGroup.ext
  intro i j
  change (!![(a : F),0;0,1] * (J F).val) i j =
    ((upper a 0).val * (J F).val * !![(a : F),0;0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [upper,J,form]

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## Orders for the two affine subgroups of PGL₂

The full group of dilations gives divisibility by q − 1. Restricting
to square dilations and using the other coset in the dihedral extension
gives a separate parity constraint on the two affine orders.
-/

section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

namespace Odd

variable {F M : Type} [Field F] [Field M] [NumberField M]

theorem square_pair : FrobeniusPair (squareTorus F) (additive F) :=
  (affine_pair (le_refl (T F))).map (embed F) embed_injective

theorem square_comm : IsMulCommutative (squareTorus F) := by
  rw [squareTorus,← diag_range,← MonoidHom.range_comp]
  infer_instance

theorem additive_comm : IsMulCommutative (additive F) := by
  apply IsMulCommutative.of_comm
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  apply Subtype.ext
  change x * y = y * x
  obtain ⟨a,rfl⟩ := mem_additive.mp hx
  obtain ⟨b,rfl⟩ := mem_additive.mp hy
  rw [← map_mul,← map_mul,tr_mul,tr_mul,add_comm]

variable [Fintype F]

theorem finite_projective : Finite PGL(2,F) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

attribute [local instance] finite_projective square_comm additive_comm

theorem card_square (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (squareTorus F) + 1 = Fintype.card F := by
  rw [squareTorus,card_map_of_injective embed_injective,card_T hq]

theorem card_square_affine :
    Nat.card (squareTorus F ⊔ additive F : Subgroup PGL(2,F)) =
    Nat.card (squareTorus F) * Fintype.card F := by
  rw [← Nat.card_congr square_pair.equiv,Nat.card_prod,card_additive]

/-- At each point, w counts the drop to the translations in units of q − 1.
Here c is the torus order, a is the translation order and b the affine order. -/
structure ProjectiveOrders (q : ℕ) (m a b c r : ℤ) : Prop where
  nonneg : 0 ≤ b
  le : b ≤ a
  reflection : 2*r - m ≤ c
  parity : 2 ∣ a-b
  loss : ∃ w : ℤ, 0 ≤ w ∧ m = a + (q-1:ℤ)*w ∧ c = b + 2*w

variable (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ in
theorem projective_orders (hq : Fintype.card F % 2 = 1) (s : ℂ) :
    ProjectiveOrders (Fintype.card F) (multiplicity (subfield ρ ⊥) s)
      (multiplicity (subfield ρ (additive F)) s)
      (multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s)
      (multiplicity (subfield ρ (squareTorus F)) s)
      (multiplicity (subfield ρ (zpowers (weyl F))) s) := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨D,hd,he⟩ := reflection_difference ρ hρ weyl_square (squareTorus F) weyl_outside
    weyl_inverts weyl_conjugate s
  have ht : (Fintype.card F : ℤ) - 1 = 2 * Nat.card (squareTorus F) := by
    have := card_square hq
    omega
  have hpos : (0 : ℤ) < Nat.card (squareTorus F) := by exact_mod_cast Nat.card_pos
  obtain ⟨w,hw⟩ := dilate_pair.divides ρ hρ s
  rw [card_dilate,Int.natCast_sub Fintype.card_pos, Nat.cast_one,ht] at hw
  have hs := square_pair.loss ρ hρ s
  have hc := mul_left_cancel₀ hpos.ne' (hs.symm.trans (hw.trans
    (show 2 * (Nat.card (squareTorus F) : ℤ) * w = Nat.card (squareTorus F) * (2*w) by ring)))
  have hp := sub_nonneg.mpr (fixed_le_top ρ hρ (additive F) s)
  rw [hw] at hp
  have hw' : 0 ≤ w := nonneg_of_mul_nonneg_right hp (by positivity)
  have hil : 2 ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (additive F)) s :=
    ⟨_,hw.trans (mul_assoc _ _ _)⟩
  refine ⟨multiplicity_nonneg _ _,?_,by omega,by omega,w,hw',?_,by omega⟩
  · rw [sup_comm]
    exact adjoin_le ρ hρ square_pair.normalizes s
  · rw [ht]
    omega

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## Summing over the trace fibers of SL₂

With the upper right entry nonzero, the first diagonal entry and the
trace determine the matrix. The remaining matrices lie in the lower
Borel and have the same traces as the split torus.
-/

section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

private def traceParam : (Fˣ × F × F) ⊕ (Fˣ × F) → SL(2,F)
  | .inl (b,a,t) =>
    ⟨!![a,(b:F); (a*(t-a)-1)/(b:F),t-a],by
      rw [det_fin_two_of,mul_div_cancel₀ _ b.ne_zero]
      ring⟩
  | .inr (a,c) => ⟨!![(a:F),0; c,(a⁻¹:Fˣ)],by simp⟩

private theorem traceParam_bijective : Function.Bijective (traceParam (F := F)) := by
  constructor
  · rintro (⟨b,a,t⟩|⟨a,c⟩) (⟨b',a',t'⟩|⟨a',c'⟩) he <;>
      have h := congrArg (fun g : SL(2,F) => g 0 1) he
    · have hb : b = b' := Units.ext h
      have ha : a = a' := congrArg (fun g : SL(2,F) => g 0 0) he
      have ht : t-a = t'-a' := congrArg (fun g : SL(2,F) => g 1 1) he
      rw [ha] at ht
      rw [hb,ha,sub_left_inj.mp ht]
    · exact (b.ne_zero h).elim
    · exact (b'.ne_zero h.symm).elim
    · have ha : a = a' := Units.ext (congrArg (fun g : SL(2,F) => g 0 0) he)
      have hc : c = c' := congrArg (fun g : SL(2,F) => g 1 0) he
      rw [ha,hc]
  · intro g
    have h := g.property
    rw [det_fin_two] at h
    by_cases hz : g 0 1 = 0
    · rw [hz,zero_mul,sub_zero] at h
      have hn := left_ne_zero_of_mul_eq_one h
      refine ⟨.inr (Units.mk0 _ hn,g 1 0),Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceParam,hz]
      exact inv_eq_of_mul_eq_one_right h
    · refine ⟨.inl (Units.mk0 _ hz,g 0 0,g 0 0 + g 1 1),Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [traceParam]
      rw [div_eq_iff hz]
      linear_combination h

variable [Fintype F]

theorem trace_sum (f : F → ℝ) :
    ∑ g : SL(2,F), f g.val.trace =
      Fintype.card F * ((Fintype.card F:ℝ)-1) * (∑ t : F, f t) +
        Fintype.card F * ∑ g : torus F, f g.val.val.trace := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ traceParam_bijective),
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Equiv.sum_comp torusEquiv]
  simp only [Fintype.sum_prod_type,Equiv.ofBijective_apply,traceParam,torusEquiv,upper,
    trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_sub_cancel]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  ring

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Complementary trace counts on the norm-one tori

For each trace, its multiplicities on the split and nonsplit tori
sum to two. Counting both tori in norm coordinates avoids any choice
of generators or quadratic field extension.
-/

section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

def normTorus (d : F) : Subgroup SL(2,F) where
  carrier := {g | g 1 1 = g 0 0 ∧ g 0 1 = d * g 1 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    simp only [Set.mem_ofPred,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hg,hg',hh,hh']
    constructor <;> ring
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    simp [SpecialLinearGroup.coe_inv,adjugate_fin_two,hg,hg']

theorem neg_one_mem_norm (d : F) : (-1 : SL(2,F)) ∈ normTorus d := by
  simp [normTorus]

abbrev normPair (d : F) := Σ x : F, {y : F // d*y^2 = x^2-1}

def normEquiv (d : F) : normPair d ≃ normTorus d :=
  Equiv.ofBijective (fun p =>
    ⟨⟨!![p.1, d*p.2.val; p.2.val, p.1],by rw [det_fin_two_of]; linear_combination -p.2.property⟩,
      rfl,rfl⟩) (by
    constructor
    · rintro ⟨x,⟨y,hy⟩⟩ ⟨z,⟨u,hu⟩⟩ he
      have hx : x = z := congrArg (fun g : normTorus d => g.val 0 0) he
      have h : y = u := congrArg (fun g : normTorus d => g.val 1 0) he
      subst z u
      rfl
    · rintro ⟨g,hg,hg'⟩
      have he := g.property
      rw [det_fin_two,hg,hg'] at he
      refine ⟨⟨g 0 0,g 1 0,by linear_combination -he⟩,Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hg,hg'])

private def splitParam (h : (2:F) ≠ 0) (u : Fˣ) : normPair (1:F) :=
  ⟨((u:F) + ↑u⁻¹)/2,((u:F) - ↑u⁻¹)/2,by
    field_simp
    linear_combination -4 * (Units.mul_inv u)⟩

private def splitEquiv (h : (2:F) ≠ 0) : Fˣ ≃ normPair (1:F) where
  toFun := splitParam h
  invFun p := ⟨p.1+p.2.val,p.1-p.2.val,by linear_combination -p.2.property,
    by linear_combination -p.2.property⟩
  left_inv u := by
    apply Units.ext
    change ((u:F) + ↑u⁻¹)/2 + ((u:F) - ↑u⁻¹)/2 = (u:F)
    field_simp
    ring
  right_inv := by
    rintro ⟨x,⟨y,hy⟩⟩
    have he : (x+y+(x-y))/2 = x := by field_simp; ring
    have he' : (x+y-(x-y))/2 = y := by field_simp; ring
    apply Sigma.ext he
    refine (Subtype.heq_iff_coe_eq ?_).mpr he'
    intro u
    exact iff_of_eq (congrArg (fun z : F => 1 * u^2 = z^2-1) he)

variable [Fintype F]

private theorem split_sum (h : (2:F) ≠ 0) (f : F → ℝ) :
    ∑ g : torus F, f g.val.val.trace = ∑ g : normTorus (1:F), f g.val.val.trace := by
  rw [← Equiv.sum_comp torusEquiv,← Equiv.sum_comp (normEquiv 1),
    ← Equiv.sum_comp (splitEquiv h)]
  refine sum_congr rfl fun u _ => congrArg f ?_
  rw [trace_fin_two,trace_fin_two]
  change (u:F) + ↑u⁻¹ = ((u:F) + ↑u⁻¹)/2 + ((u:F) + ↑u⁻¹)/2
  field_simp
  ring

private theorem norm_sum (d : F) (f : F → ℝ) :
    ∑ g : normTorus d, f g.val.val.trace =
      ∑ x : F, (Fintype.card {y : F // d*y^2 = x^2-1} : ℝ) * f (2*x) := by
  rw [← Equiv.sum_comp (normEquiv d),Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change ∑ y : {y : F // d*y^2 = x^2-1}, f (trace !![x,d*y.val; y.val,x]) = _
  simp [trace_fin_two,two_mul]

private theorem norm_count (h : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) (t : F) :
    (Fintype.card {y : F // d*y^2 = t} : ℤ) = quadraticChar F (d⁻¹ * t) + 1 := by
  have he : (fun y : F => d*y^2 = t) = (fun y : F => y^2 = d⁻¹ * t) := by
    funext y
    apply propext
    field_simp
  rw [← Nat.card_eq_fintype_card,he,← quadraticChar_card_sqrts h, Set.toFinset_card,
    Nat.card_eq_fintype_card]
  rfl

theorem complementary_traces (h : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d)
    (f : F → ℝ) :
    (∑ g : torus F, f g.val.val.trace) + (∑ g : normTorus d, f g.val.val.trace) =
      2 * ∑ t : F, f t := by
  have hn : d ≠ 0 := by rintro rfl; exact hd ⟨0,by simp⟩
  have hi : ¬ IsSquare d⁻¹ := by simpa using hd
  have h₂ : (2:F) ≠ 0 := Ring.two_ne_zero h
  rw [split_sum h₂,norm_sum,norm_sum,← sum_add_distrib,← Equiv.sum_comp
    (Equiv.mulLeft₀ (2:F) h₂) f,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_mul]
  change _ * f (2*x) = 2 * f (2*x)
  congr 1
  have he := congrArg₂ (·+·) (norm_count h (one_ne_zero : (1:F) ≠ 0) (x^2-1))
    (norm_count h hn (x^2-1))
  rw [inv_one,one_mul,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hi] at he
  have he' : (Fintype.card {y : F // 1*y^2 = x^2-1} : ℤ) +
      Fintype.card {y : F // d*y^2 = x^2-1} = 2 := by
    rw [he]
    ring
  exact_mod_cast he'

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Classes and traces in PGL₂

Every nonscalar determinant-one matrix is conjugate to the companion
matrix of its characteristic polynomial. The change of basis is in GL₂,
which is why the two unipotent classes can be handled together here.
-/

section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

variable (F) in
def project : SL(2,F) →* PGL(2,F) := (embed F).comp (proj F)

@[simp] theorem project_neg (g : SL(2,F)) : project F (-g) = project F g := by
  simp [project,proj_neg]

def companion (t : F) : SL(2,F) :=
  ⟨!![0,-1;1,t],by simp⟩

private theorem cyclic_vector (g : SL(2,F)) (h : project F g ≠ 1) :
    ∃ x y : F, x * (g 1 0*x + g 1 1*y) - y * (g 0 0*x + g 0 1*y) ≠ 0 := by
  by_contra! hbad
  have hc : g 1 0 = 0 := by simpa using hbad 1 0
  have hb : g 0 1 = 0 := by simpa using hbad 0 1
  have hd : g 1 1 = g 0 0 := by simpa [hc,hb,sub_eq_zero] using hbad 1 1
  have ha : g 0 0 ^ 2 = (1:F)^2 := by
    simpa only [sq,det_fin_two,hb,hd,zero_mul,sub_zero,one_mul] using g.property
  apply h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ha with e|e
  · have he : g = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc,hb,hd,e]
    rw [he,map_one]
  · have he : g = -1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc,hb,hd,e]
    rw [he,project_neg,map_one]

theorem companion_conj (g : SL(2,F)) (h : project F g ≠ 1) :
    IsConj (project F (companion g.val.trace)) (project F g) := by
  obtain ⟨x,y,he⟩ := cyclic_vector g h
  let m := !![x, g 0 0*x + g 0 1*y; y, g 1 0*x + g 1 1*y]
  let w := GeneralLinearGroup.mkOfDetNeZero m (by
    rw [show m.det = _ from det_fin_two_of ..,mul_comm (_+_) y]
    exact he)
  refine ⟨toUnits (ProjGenLinGroup.mk w),?_⟩
  change ProjGenLinGroup.mk w * ProjGenLinGroup.mk
    (SpecialLinearGroup.toGL (companion g.val.trace)) =
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL g) * ProjGenLinGroup.mk w
  rw [← map_mul,← map_mul]
  apply congrArg
  apply GeneralLinearGroup.ext
  intro i j
  change (m * (companion g.val.trace).val) i j = (g.val * m) i j
  have hd := g.property
  rw [det_fin_two] at hd
  fin_cases i <;> fin_cases j <;> simp [m,companion,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination x * hd
  · linear_combination y * hd

theorem project_conj {g k : SL(2,F)} (hg : project F g ≠ 1) (hk : project F k ≠ 1)
    (ht : g.val.trace = k.val.trace) : IsConj (project F g) (project F k) := by
  have h := companion_conj g hg
  rw [ht] at h
  exact h.symm.trans (companion_conj k hk)

theorem project_eq_one {g : SL(2,F)} : project F g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [project,MonoidHom.comp_apply,← map_one (embed F),embed_injective.eq_iff,
    ← MonoidHom.mem_ker,proj_ker]

theorem project_trace_zero (h₂ : (2:F) ≠ 0) {g : SL(2,F)} (ht : g.val.trace = 0) :
    project F g ≠ 1 := by
  rintro h
  rcases project_eq_one.mp h with rfl|rfl <;> simp [h₂] at ht

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## The square map on PGL₂

The class of A + I, for A in SL₂ with trace different from −2, squares
to the class of A. This parametrizes the projective matrices of nonzero
trace. Matrices of trace zero square to the identity projectively.
-/

section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F]

private theorem scalar_mul_val (g : GL (Fin 2) F) (u : Fˣ) :
    (g * GeneralLinearGroup.scalar _ u).val = (u:F) • g.val := by
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem card_PGL₂ (F : Type) [Field F] [Fintype F] :
    Nat.card PGL(2,F) = Nat.card SL(2,F) := by
  have ha : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := F)) := by
    intro a b he
    have hh := congrArg (fun u : GL (Fin 2) F => u.val 0 0) he
    exact Units.ext (by simpa using hh)
  have he := Subgroup.card_ker_mul_card_of_surjective
    (ProjGenLinGroup.mk_surjective (n := Fin 2) (R := F))
  rw [ProjGenLinGroup.ker_mk, GeneralLinearGroup.center_eq_range_scalar,
    ← Nat.card_congr (MonoidHom.ofInjective ha).toEquiv,← card_SL_mul_card_units,
    mul_comm] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

private theorem scale_equiv {g h : GL (Fin 2) F} :
    ProjGenLinGroup.mk g = ProjGenLinGroup.mk h ↔ ∃ u : Fˣ, (u:F) • g.val = h.val := by
  simp only [ProjGenLinGroup.mk_eq_mk_iff, Units.ext_iff, scalar_mul_val]

private theorem det_plus (a : SL(2,F)) :
    (a.val + 1).det = a.val.trace + 2 := by
  have h := a.property
  rw [det_fin_two] at h
  simp [det_fin_two,trace_fin_two]
  linear_combination h

private theorem trace_plus (a : SL(2,F)) :
    (a.val + 1).trace = a.val.trace + 2 := by simp

private def plus (a : SL(2,F)) (ha : a.val.trace ≠ -2) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (a.val + 1)
    (by rw [det_plus]; exact mt eq_neg_of_add_eq_zero_left ha)

private def root (a : SL(2,F)) (ha : a.val.trace ≠ -2) : PGL(2,F) :=
  ProjGenLinGroup.mk (plus a ha)

private theorem cayley (g : Matrix (Fin 2) (Fin 2) F) :
    g*g + g.det • (1 : Matrix (Fin 2) (Fin 2) F) = g.trace • g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,det_fin_two] <;> ring

private theorem root_square (a : SL(2,F)) (ha : a.val.trace ≠ -2) :
    project F a = root a ha * root a ha := by
  rw [root,← map_mul]
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL a) = _
  apply scale_equiv.mpr
  refine ⟨Units.mk0 (a.val.trace+2) (mt eq_neg_of_add_eq_zero_left ha),?_⟩
  change (a.val.trace+2) • a.val = (a.val+1)*(a.val+1)
  have hc := cayley a.val
  rw [a.property,one_smul] at hc
  rw [add_mul,mul_add,mul_one,one_mul,add_smul,two_smul,← hc]
  abel

private theorem root_inj {a b : SL(2,F)} {ha : a.val.trace ≠ -2} {hb : b.val.trace ≠ -2}
    (he : root a ha = root b hb) : a = b := by
  obtain ⟨u,hu⟩ := scale_equiv.mp he
  change (u:F) • (a.val + 1) = b.val + 1 at hu
  have hd := congrArg Matrix.det hu
  have ht := congrArg Matrix.trace hu
  rw [det_smul,det_plus,det_plus,Fintype.card_fin] at hd
  rw [trace_smul,smul_eq_mul,trace_plus,trace_plus] at ht
  have hh : (u:F) = 1 := by
    have hn : a.val.trace+2 ≠ 0 := mt eq_neg_of_add_eq_zero_left ha
    apply mul_right_cancel₀ (mul_ne_zero u.ne_zero hn)
    rw [one_mul,← mul_assoc,← sq,hd,ht]
  rw [hh,one_smul] at hu
  exact Subtype.ext (add_right_cancel hu)

private theorem root_surj (x : PGL(2,F)) (hx : x*x ≠ 1) :
    ∃ (a : SL(2,F)) (ha : a.val.trace ≠ -2), root a ha = x := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hd := g.det_ne_zero
  have hc := cayley g.val
  have ht : g.val.trace ≠ 0 := by
    intro ht
    apply hx
    rw [← map_mul,← ProjGenLinGroup.mk_one]
    symm
    refine scale_equiv.mpr ⟨Units.mk0 _ (neg_ne_zero.mpr hd),?_⟩
    change (-g.val.det) • (1 : Matrix (Fin 2) (Fin 2) F) = g.val * g.val
    rw [ht,zero_smul] at hc
    rw [neg_smul,← eq_neg_of_add_eq_zero_left hc]
  let a : SL(2,F) := ⟨g.val.det⁻¹ • (g.val * g.val),by
    rw [det_smul,Fintype.card_fin,det_mul]
    field_simp⟩
  have he : (g.val.trace / g.val.det) • g.val = a.val + 1 := by
    rw [div_eq_inv_mul,← smul_smul,← hc,smul_add,inv_smul_smul₀ hd]
  have ha : a.val.trace ≠ -2 := by
    have hh := congrArg Matrix.det he
    rw [det_smul,det_plus] at hh
    intro he'
    rw [he',neg_add_cancel] at hh
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero ht hd)) hd hh
  refine ⟨a,ha,?_⟩
  symm
  exact scale_equiv.mpr ⟨Units.mk0 _ (div_ne_zero ht hd),he⟩

theorem projective_square_sum [Fintype F] [Fintype PGL(2,F)]
    (v : PGL(2,F) → ℝ) :
    ∑ a : SL(2,F) with a.val.trace ≠ -2, (v (project F a) - v 1) =
      ∑ g : PGL(2,F), (v (g*g) - v 1) := by
  refine sum_bij_ne_zero (fun a ha _ => root a (mem_filter.mp ha).2)
    (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ => root_inj) ?_ ?_
  · intro x _ hx
    obtain ⟨a,ha,rfl⟩ := root_surj x (by intro h; rw [h,sub_self] at hx; exact hx rfl)
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,by rw [root_square a ha]; exact hx,rfl⟩
  · intro a ha _
    rw [root_square a (mem_filter.mp ha).2]

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## A torus relation for projective class functions

A class function on PGL₂ pulled back to SL₂ differs from a function
of the trace only at the two central matrices. Keeping both correction
terms gives the difference between the identity and unipotent values.
-/

section

open Finset Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

attribute [-instance] MonoidHom.fintypeRange MonoidHom.decidableMemRange in
theorem sum_hom_range (p : H →* G) (f : G → ℝ) :
    ∑ h : H, f (p h) = Nat.card H * classMean f p.range := by
  apply mul_left_cancel₀ (show (Nat.card p.range : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [mul_left_comm _ (Nat.card H : ℝ),mul_classMean]
  have hl (g : p.range) : ∑ h : H, f (p h * g.val) = ∑ h : H, f (p h) := by
    obtain ⟨_,x,rfl⟩ := g
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun h => by simp
  have hr (h : H) : ∑ g : p.range, f (p h * g.val) = ∑ g : p.range, f g.val :=
    Fintype.sum_equiv (Equiv.mulLeft (p.rangeRestrict h)) _ _ fun _ => rfl
  have he := sum_comm (s := (univ : Finset p.range)) (t := (univ : Finset H))
    (f := fun g h => f (p h * g.val))
  simpa only [hl,hr,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] using he

theorem sum_hom_map (p : H →* G) (f : G → ℝ) (K : Subgroup H) :
    ∑ h : K, f (p h.val) = Nat.card K * classMean f (K.map p) := by
  simpa only [MonoidHom.range_comp,subtype_range,MonoidHom.comp_apply,Subgroup.subtype_apply]
    using sum_hom_range (p.comp K.subtype) f

namespace Odd

open Split

variable {F : Type} [Field F] [Fintype F] [Fintype PGL(2,F)]
    (v : PGL(2,F) → ℝ) (hv : ∀ ⦃x y⦄, IsConj x y → v x = v y)

private def pull (t : F) : ℝ := v (project F (companion t))

include hv in
omit [Fintype F] [Fintype PGL(2,F)] in
private theorem central_value (h : (-1:F) ≠ 1) (g : SL(2,F)) :
    v (project F g) = pull v g.val.trace +
      (if g = 1 then v 1 - v (embed F (tr 1)) else 0) +
      (if g = -1 then v 1 - v (embed F (tr 1)) else 0) := by
  have hn : (-1 : SL(2,F)) ≠ 1 := fun e => h (congrArg (fun k : SL(2,F) => k 0 0) e)
  have he : project F (upper 1 1) ≠ 1 := by
    change embed F (tr 1) ≠ 1
    rw [← map_one (embed F),embed_injective.ne_iff,← tr_zero]
    exact tr_injective.ne one_ne_zero
  have hp (x : SL(2,F)) (hx : project F x ≠ 1) :
      pull v x.val.trace = v (project F x) := hv (companion_conj x hx)
  by_cases hg : project F g = 1
  · rcases project_eq_one.mp hg with rfl|rfl
    · have ht : (1 : SL(2,F)).val.trace = (upper 1 1 : SL(2,F)).val.trace := by
        simp [trace_fin_two,upper,one_add_one_eq_two]
      rw [ite_eq_left rfl,ite_eq_right hn.symm,map_one,ht,hp _ he]
      change _ = v (embed F (tr 1)) + _ + _
      ring
    · have ht : (-1 : SL(2,F)).val.trace = (-(upper 1 1) : SL(2,F)).val.trace := by
        change (-((1 : SL(2,F)).val)).trace = (-(upper 1 1 : SL(2,F)).val).trace
        rw [trace_neg,trace_neg]
        simp [trace_fin_two,upper,one_add_one_eq_two]
      rw [ite_eq_right hn,ite_eq_left rfl,project_neg,map_one,ht,
        hp _ (by rw [project_neg]; exact he),project_neg]
      change _ = v (embed F (tr 1)) + _ + _
      ring
  · have hh := not_or.mp (mt project_eq_one.mpr hg)
    rw [ite_eq_right hh.1,ite_eq_right hh.2,hp _ hg,add_zero,add_zero]

include hv in
private theorem trace_correction (h : (-1:F) ≠ 1) (K : Subgroup SL(2,F)) (hk : -1 ∈ K) :
    (Nat.card K : ℝ) * classMean v (K.map (project F)) =
      (∑ g : K, pull v g.val.val.trace) + 2 * (v 1 - v (embed F (tr 1))) := by
  rw [← sum_hom_map]
  simp_rw [central_value v hv h, sum_add_distrib,
    show ∀ g : K, g.val = 1 ↔ g = 1 from fun _ => ⟨fun he => Subtype.ext he,by rintro rfl; rfl⟩,
    show ∀ g : K, g.val = -1 ↔ g = ⟨-1,hk⟩ from fun _ => ⟨fun he => Subtype.ext he,by rintro rfl; rfl⟩]
  simp [two_mul,add_assoc]

omit [Fintype PGL(2,F)] in
theorem norm_card (h : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d) :
    Nat.card (normTorus d) = Fintype.card F + 1 := by
  have he := complementary_traces h hd (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    card_torus] at he
  rw [Nat.card_eq_fintype_card (α := Fˣ),Nat.card_eq_fintype_card (α := F),card_field F] at he
  exact_mod_cast (show (Nat.card (normTorus d) : ℝ) = Fintype.card F + 1 by
    rw [card_field F]
    push_cast at *
    linarith)

include hv in
theorem torus_means (h : ringChar F ≠ 2) (hn : (-1:F) ≠ 1) {d : F} (hd : ¬ IsSquare d) :
    (Fintype.card F : ℝ) * (classMean v ((torus F).map (project F)) +
      classMean v ((normTorus d).map (project F)) - 2*classMean v (project F).range) =
        4 * (v 1 - v (embed F (tr 1))) := by
  have hu := trace_correction v hv hn ⊤ (mem_top _)
  rw [Subgroup.card_top,Subgroup.map_top,← (Subgroup.topEquiv (G := SL(2,F))).symm.toEquiv.sum_comp,
    card_SL₂] at hu
  have hc := trace_correction v hv hn (torus F) ⟨-1, upper_neg_one⟩
  have hn' := trace_correction v hv hn (normTorus d) (neg_one_mem_norm d)
  rw [norm_card h hd] at hn'
  rw [card_torus,Fintype.card_units] at hc
  change _ = (∑ g : SL(2,F), pull v g.val.trace) + _ at hu
  rw [trace_sum] at hu
  have ht := complementary_traces h hd (pull v)
  have hp : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h₀ : (0:ℝ) < (Fintype.card F:ℝ)-1 := by linarith
  simp only [Nat.cast_mul,Nat.cast_sub Fintype.card_pos,Nat.cast_one,Nat.cast_add] at hu hc hn'
  apply mul_left_cancel₀ (show ((Fintype.card F:ℝ)-1)*((Fintype.card F:ℝ)+1) ≠ 0 by positivity)
  let q := (Fintype.card F:ℝ)
  linear_combination q*(q+1) * hc + q*(q-1) * hn' - 2*hu + q*(q-1)*ht

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## The Weyl element and a translation in characteristic three

The subgroup over the prime field supplies a tetrahedron in which a
translation cycles the involutions. Thus the absence of a loss to the
translation group forces the absence of a loss to the Weyl element.
-/

section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [CharP F 3]

theorem translation_frame :
    ∃ y : PGL(2,F), Frame (weyl F) y (embed F (tr 1)) := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  let Y : SL(2,F) := form (-1) (-1) (-1) (by linear_combination h3)
  refine ⟨embed F (proj F Y),weyl_ne,weyl_square,?_,?_,?_⟩
  · have hh : (1:F)+1+1 = 0 := by linear_combination h3
    rw [← map_pow,pow_succ,sq,tr_mul,tr_mul,hh,tr_zero,map_one]
  · rw [weyl,tr,← map_mul,← map_mul,← map_mul,← map_mul]
    refine congrArg (embed F) (congrArg (proj F) ?_)
    apply Subtype.ext
    change (upper 1 1).val * (J F).val = Y.val * (upper 1 1).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y,upper,J,form]
    linear_combination h3
  · rw [weyl,tr,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul]
    apply congrArg (embed F)
    apply proj_eq_iff.mpr
    right
    apply Subtype.ext
    change (upper 1 1).val * Y.val = -((J F).val * Y.val * (upper 1 1).val)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y,upper,J,form] <;> first | linear_combination h3 | linear_combination -h3

end TruthMines.ZetaMultiplicity.Odd

end
