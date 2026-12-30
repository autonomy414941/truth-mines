module

public import TruthMines.Results.ZetaMultiplicity.CriticalOrders
public import TruthMines.Results.ZetaMultiplicity.ProjectiveTrace
import all TruthMines.Results.ZetaMultiplicity.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# High Orders for Odd PGL₂

Even maximum degrees, affine induction, projective sums, nonsplit frame, Frobenius-Schur indicator, maximum irreducible degrees, `Odd.projective_square`, and `Odd.projective_ternary`.
-/

@[expose] public noncomputable section
/-!
## An irreducible with translation invariants

A nonzero space of U-invariants contains a line stable under the
affine group B, since B/U is abelian. Inducing from that line bounds
the original degree by the index of B.
-/

section

open TruthMines.Core.NumberTheory Artin Subgroup
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

private theorem common_irred (A B : Artin ℂ G) (hp : 0 < A.pair B) :
    ∃ j : Irr ℂ G, 0 < A.mult j ∧ 0 < B.mult j := by
  by_contra! h
  rw [A.pair_decomp B _ (Finset.Subset.refl _)] at hp
  have he (j : Irr ℂ G) (_hj : j ∈ A.constituents) : A.mult j * B.mult j = 0 := by
    rcases Nat.eq_zero_or_pos (A.mult j) with hh|hh
    · simp [hh]
    rw [Nat.eq_zero_of_le_zero (h j hh),mul_zero]
  rw [Finset.sum_eq_zero he] at hp
  exact lt_irrefl _ hp

private theorem fixed_nonzero {H : Subgroup G} {A : Artin ℂ G}
    (h : 0 < (cosetRep H).pair A) :
    ∃ x : A.V, x ≠ 0 ∧ ∀ g ∈ H, A.ρ g x = x := by
  rw [cosetRep,pair_perm] at h
  let := Module.finrank_pos_iff.mp h
  obtain ⟨x,hx⟩ := exists_ne (0 : (A.restrict H).ρ.invariants)
  exact ⟨x.val,fun he => hx (Subtype.ext he),fun g hg => x.property ⟨g,hg⟩⟩

private theorem fixed_pos {H : Subgroup G} (A : Artin ℂ G) {x : A.V}
    (hn : x ≠ 0) (h : ∀ g ∈ H, A.ρ g x = x) :
    0 < (cosetRep H).pair A := by
  rw [cosetRep,pair_perm,Module.finrank_pos_iff]
  refine ⟨⟨⟨x,?_⟩,0,fun e => hn (congrArg Subtype.val e)⟩⟩
  exact fun g => h g.val g.property

theorem affine_degree {C U : Subgroup G} [IsMulCommutative C]
    (hn : C ≤ normalizer U) (i : Irr ℂ G)
    (hi : 0 < (cosetRep U).mult i) : i.rep.dim ≤ (U ⊔ C).index := by
  let B : Subgroup G := U ⊔ C
  have hu : U ≤ B := le_sup_left
  let N := U.subgroupOf B
  let : N.Normal := (normal_subgroupOf_iff_le_normalizer hu).mpr (sup_le U.le_normalizer hn)
  rw [mult,pair_comm] at hi
  obtain ⟨x,hx,he⟩ := fixed_nonzero hi
  have hv : 0 < (cosetRep N).pair (i.rep.restrict B) :=
    fixed_pos (x := x) _ hx (fun g hg => he g.val hg)
  obtain ⟨j,hj,hij⟩ := common_irred _ _ hv
  rw [mult,pair_comm] at hj
  obtain ⟨y,hy,hy'⟩ := fixed_nonzero hj
  have hk := j.irred.le_ker_of_fixed N hy hy'
  have hd : j.rep.dim = 1 := by
    refine j.irred.dim_of_rho_comm fun g t => ?_
    have he : g*t/(t*g) ∈ N := adjoin_commutes hn g t
    have hu := MonoidHom.mem_ker.mp (hk he)
    rw [div_eq_mul_inv,map_mul] at hu
    have hh := congrArg (fun w => w * j.rep.ρ (t*g)) hu
    simp only [mul_assoc,← map_mul,inv_mul_cancel,mul_one,one_mul] at hh
    exact show j.rep.ρ g * j.rep.ρ t = j.rep.ρ t * j.rep.ρ g by
      rw [← map_mul,← map_mul]; exact hh
  have ho : IsOpen (B : Set G) := isOpen_discrete _
  have hp : 0 < i.rep.pair (j.rep.fromOpen ho) := by
    rw [pair_fromOpen_right,pair_comm]
    exact hij
  simpa only [dim_fromOpen,hd,mul_one] using i.irred.dim_le_of_pair_pos hp

end TruthMines.ZetaMultiplicity

end

/-!
## Zeros at every irreducible degree

The upper bound q+1 is attained. The irreducibles realizing it are
detected by comparing the split dihedral and Borel permutation modules.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

theorem exists_mult_gt {H K : Subgroup G} (h : Nat.card H < Nat.card K) :
    ∃ i : Irr ℂ G, (cosetRep K).mult i < (cosetRep H).mult i := by
  by_contra! hh
  have hd : H.index ≤ K.index := by
    simpa only [cosetRep,dim_perm] using dim_le_of_mult_le _ _ hh
  have he := (Nat.mul_le_mul_left (Nat.card H) hd).trans_lt
    (Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero K.index_ne_zero_of_finite))
  rw [H.card_mul_index,K.card_mul_index] at he
  exact lt_irrefl _ he

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem exists_maximum (hq : 2 < Fintype.card F) :
    ∃ i : Irr ℂ SL(2,F), i.rep.dim = Fintype.card F + 1 := by
  have hh : Nat.card (dihedral F) < Nat.card (borel F) := by
    rw [card_dihedral,card_borel,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hq Fintype.card_pos
  obtain ⟨i,hi⟩ := exists_mult_gt hh
  have := dihedral_mult i
  have := twice_dihedral i
  refine ⟨i,?_⟩
  rcases degree_model i with h|h
  · have := coset_antitone (show borel F ≤ ⊤ from le_top) i
    have := (dim_pos_iff i.rep).mpr i.irred.nontrivial
    omega
  · rw [card_field F]
    omega

/-- Hu–Kaneko–Martin–Schildkraut Conjecture 6.2 in even characteristic. -/
theorem irreducible_zeros {M : Type} [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : 2 < Fintype.card F)
    (i : Irr ℂ SL(2,F)) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ zeta M z = 0 ∧
      (i.rep.dim : WithTop ℤ) ≤ meromorphicOrderAt (zeta M) z := by
  obtain ⟨z,ht,hl,hu,hz,he⟩ := high_zeros ρ hρ hq T
  exact ⟨z,ht,hl,hu,hz,le_trans (by exact_mod_cast degree_le i) he⟩

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## The two torus orders

If w is the drop to the translations in units of q − 1, the sum of
the two torus orders is 4w plus twice the order for the field fixed
by the projective special linear group.
-/

section

open Finset Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [Fintype F]

theorem card_project (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (project F).range = Fintype.card F * (Fintype.card F - 1) *
      (Fintype.card F + 1) := by
  rw [← card_SL₂,project,MonoidHom.range_comp,card_map_of_injective embed_injective,
    ← Subgroup.map_top,proj_card_double (minus_one_ne hq) _ (mem_top _),Subgroup.card_top]

variable [Fintype PGL(2,F)]

theorem additive_value (v : PGL(2,F) → ℝ) (hv : ∀ ⦃x y⦄, IsConj x y → v x = v y) :
    (Fintype.card F:ℝ) * classMean v (additive F) =
      v 1 + ((Fintype.card F:ℝ)-1) * v (embed F (tr 1)) := by
  have he := sum_hom_map (project F) v (translations F)
  rw [← Equiv.sum_comp translationsEquiv,card_translations,project,← Subgroup.map_map] at he
  rw [additive,U,← he]
  change ∑ x : F, v (embed F (tr x)) = _
  have hx (x : F) : v (embed F (tr x)) =
      (if x = 0 then v 1 - v (embed F (tr 1)) else 0) + v (embed F (tr 1)) := by
    by_cases hz : x = 0
    · simp [hz,tr_zero]
    rw [ite_eq_right hz,zero_add]
    apply hv
    refine IsConj.symm ⟨toUnits (dilate F (Units.mk0 x hz)),?_⟩
    change dilate F _ * _ = _ * dilate F _
    rw [dilate_tr, mul_one]
    rfl
  rw [sum_congr rfl (fun x _ => hx x)]
  rw [sum_add_distrib,sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,ite_eq_left (mem_univ _)]
  ring

variable {m : Subgroup PGL(2,F) → ℤ}

theorem torus_orders (hm : ClassAverages m) (hq : Fintype.card F % 2 = 1)
    {d : F} (hd : ¬ IsSquare d) {w : ℤ}
    (hw : m ⊥ = m (additive F) + ((Fintype.card F:ℤ)-1)*w) :
    m (squareTorus F) + m ((normTorus d).map (project F)) = 4*w + 2*m (project F).range := by
  obtain ⟨v,hv,he⟩ := hm.means
  have hh : ringChar F ≠ 2 := fun h => by rw [FiniteField.even_card_of_char_two h] at hq; omega
  have ht := torus_means v hv hh (minus_one_ne hq) hd
  have hu := additive_value v hv
  have h₁ : v 1 = (m ⊥ : ℝ) := by
    rw [← he, classMean]
    simp
    rfl
  rw [show (torus F).map (project F) = squareTorus F by rw [project,squareTorus,T,Subgroup.map_map],
    h₁,he,he,he] at ht
  rw [h₁,he] at hu
  have hq' : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hp : (0:ℝ) < Fintype.card F := zero_lt_one.trans hq'
  have hw' : (m ⊥ : ℝ) = m (additive F) + ((Fintype.card F:ℝ)-1)*w := by exact_mod_cast hw
  have hδ : (m ⊥ : ℝ) - v (embed F (tr 1)) = Fintype.card F * (w:ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hq'))
    linear_combination hu + (Fintype.card F:ℝ)*hw'
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply mul_left_cancel₀ hp.ne'
  linear_combination ht + 4*hδ

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## A reflection in the split torus

When −1 is a square, there is a projective involution in the split
torus which inverts the nonsplit torus. All reflections in the
resulting dihedral group have determinant-one lifts of trace zero.
-/

section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] {i : Fˣ} {d : F}

def spin (i : Fˣ) := project F (upper i 0)

theorem spin_mem (i : Fˣ) : spin i ∈ squareTorus F := mem_squareTorus.mpr ⟨i,rfl⟩

theorem spin_square (hi : (i : F)^2 = -1) : spin i * spin i = 1 := by
  have he : i*i = -1 := Units.ext (by rw [Units.val_mul, ← sq, hi]; rfl)
  rw [spin, ← map_mul, upper_mul, mul_zero, zero_mul, add_zero, he, upper_neg_one,
    project_neg, map_one]

theorem spin_trace (hi : (i : F)^2 = -1) : (upper i 0).val.trace = 0 := by
  simp [trace_fin_two, upper, inv_i hi]

theorem spin_ne (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) : spin i ≠ 1 :=
  project_trace_zero h₂ (spin_trace hi)

theorem spin_card (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) :
    Nat.card (zpowers (spin i)) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq,spin_square hi]) (spin_ne hi h₂)

theorem spin_inverts (hi : (i : F)^2 = -1) (g : PGL(2,F))
    (hg : g ∈ (normTorus d).map (project F)) : spin i * g = g⁻¹ * spin i := by
  obtain ⟨z,⟨hz,_⟩,rfl⟩ := hg
  rw [spin, ← map_inv, ← map_mul, ← map_mul]
  apply congrArg
  apply Subtype.ext
  change (upper i 0).val * z.val = z.val.adjugate * (upper i 0).val
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [adjugate_fin_two,upper,
      Matrix.mul_apply,Fin.sum_univ_two,hz,inv_i hi,mul_comm]

theorem spin_conjugate (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) (g : PGL(2,F))
    (hg : g ∈ (normTorus d).map (project F)) : IsConj (g * spin i) (spin i) := by
  obtain ⟨z,⟨hz,_⟩,rfl⟩ := hg
  have he : (z * upper i 0).val.trace = 0 := by
    change (z.val * (upper i 0).val).trace = 0
    simp [trace_fin_two,upper,Matrix.mul_apply,Fin.sum_univ_two,hz,inv_i hi]
  rw [spin, ← map_mul]
  exact project_conj (project_trace_zero h₂ he) (spin_ne hi h₂) (he.trans (spin_trace hi).symm)

theorem spin_outside (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) :
    spin i ∉ (normTorus d).map (project F) := by
  intro h
  have he := spin_conjugate hi h₂ _ h
  rw [spin_square hi] at he
  exact spin_ne hi h₂ (isConj_one_left.mp he.symm)

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## The exceptional trace fiber in the Frobenius–Schur indicator

Removing the fiber of trace −2 from SL₂ subtracts one central element
and q² − 1 elements with the value at a nonidentity translation.
The resulting square-sum formula bounds the codimension of the
translations' fixed space by q − 1.
-/

section

open Finset Matrix TruthMines.Core.NumberTheory Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [Fintype F]

private theorem trace_minus_two :
    (∑ a : SL(2,F), if a.val.trace = -2 then (1:ℝ) else 0) = (Fintype.card F:ℝ)^2 := by
  have he (u : Fˣ) : (upper u 0).val.trace = -2 ↔ u = -1 := by
    constructor
    · intro h
      simp only [upper,trace_fin_two, Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h
      apply Units.ext
      change (u:F) = -1
      apply eq_neg_of_add_eq_zero_left
      apply sq_eq_zero_iff.mp
      have hh := Units.mul_inv u
      linear_combination (u:F)*h - hh
    · rintro rfl
      rw [upper_neg_one]
      simp
  rw [trace_sum (fun t : F => if t = -2 then (1:ℝ) else 0),
    ← Equiv.sum_comp torusEquiv]
  have hu (a : Fˣ) : (torusEquiv a).val.val.trace = -2 ↔ a = -1 := he a
  simp only [hu,sum_ite_eq',ite_eq_left (mem_univ _)]
  ring

variable [Fintype PGL(2,F)]

theorem square_average (h₂ : (2:F) ≠ 0) (v : PGL(2,F) → ℝ)
    (hv : ∀ ⦃x y⦄, IsConj x y → v x = v y) :
    ∑ g : PGL(2,F), v (g*g) =
      Nat.card SL(2,F) * classMean v (project F).range +
        ((Fintype.card F:ℝ)^2 - 1) * (v 1 - v (embed F (tr 1))) := by
  have hw : project F (upper 1 1) ≠ 1 := by
    change embed F (tr 1) ≠ 1
    rw [← map_one (embed F),embed_injective.ne_iff,← tr_zero]
    exact tr_injective.ne one_ne_zero
  have hc (a : SL(2,F)) (ha : a.val.trace = -2) (hn : a ≠ -1) :
      v (project F a) = v (embed F (tr 1)) := by
    have hex : project F a ≠ 1 := by
      intro he
      rcases project_eq_one.mp he with he | he
      · rw [he] at ha
        simp at ha
        apply mul_ne_zero h₂ h₂
        linear_combination ha
      · exact hn he
    exact hv (project_conj hex (by rw [project_neg]; exact hw)
      (by change a.val.trace = (-(upper 1 1 : SL(2,F)).val).trace
          simp [ha,trace_fin_two,upper]; ring) |>.trans
        (by rw [project_neg]; exact IsConj.refl _))
  let u := v (embed F (tr 1)) - v 1
  have he (a : SL(2,F)) :
      (if a.val.trace = -2 then v (project F a) - v 1 else 0) =
        (if a.val.trace = -2 then (1:ℝ) else 0) * u - (if a = -1 then u else 0) := by
    by_cases hn : a = -1
    · simp [hn]
    by_cases ha : a.val.trace = -2
    · rw [ite_eq_left ha,ite_eq_left ha,ite_eq_right hn,one_mul,sub_zero,hc a ha hn]
    · simp [ha,hn]
  have hs := projective_square_sum v
  have hf := sum_filter_add_sum_filter_not (univ : Finset SL(2,F))
    (fun a => a.val.trace = -2) (fun a => v (project F a) - v 1)
  rw [show (∑ a : SL(2,F) with ¬a.val.trace = -2, (v (project F a) - v 1)) = _ from hs,
    sum_filter,sum_congr rfl (fun a _ => he a),sum_sub_distrib,
    ← sum_mul,trace_minus_two,sum_ite_eq',ite_eq_left (mem_univ _),sum_sub_distrib,
    sum_sub_distrib,sum_const,sum_const,card_univ,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card (α := PGL(2,F)),
    ← Nat.card_eq_fintype_card (α := SL(2,F)),card_PGL₂,sum_hom_range] at hf
  unfold u at hf
  linear_combination hf

variable [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]

theorem codimension_le (h₂ : (2:F) ≠ 0) (i : Irr ℂ PGL(2,F)) :
    i.rep.dim ≤ Fintype.card F - 1 + (cosetRep (additive F)).mult i := by
  let v (g : PGL(2,F)) := (i.rep.character g).re
  have hv : ∀ ⦃x y⦄, IsConj x y → v x = v y := by
    intro x y he
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    unfold v
    rw [← hg,i.rep.character_conj]
  have hc (H : Subgroup PGL(2,F)) : classMean v H = (cosetRep H).mult i := by
    rw [classMean,coset_average,mul_div_cancel_left₀ _
      (by exact_mod_cast (Nat.card_pos (α := H)).ne')]
  have h₁ : v 1 = i.rep.dim := by unfold v; rw [character_one,Complex.natCast_re]
  have hu := additive_value v hv
  rw [hc,h₁] at hu
  have hi := Indicator.le_one i.rep i.irred
  rw [Complex.re_sum, card_PGL₂] at hi
  change ∑ g, v (g*g) ≤ _ at hi
  rw [square_average h₂ v hv,hc,h₁] at hi
  have hh := (le_add_of_nonneg_left (show 0 ≤ (Nat.card SL(2,F):ℝ) *
    (cosetRep (project F).range).mult i by positivity)).trans hi
  have hq : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  suffices (i.rep.dim:ℝ) ≤ ((Fintype.card F - 1 : ℕ):ℝ) + (cosetRep (additive F)).mult i by
    exact_mod_cast this
  rw [card_SL₂,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub Fintype.card_pos,
    Nat.cast_one] at hh
  rw [Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card F * ((Fintype.card F:ℝ)+1) by positivity)
  linear_combination hh - ((Fintype.card F:ℝ)+1)*hu

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## The maximum irreducible degree of PGL₂ in odd characteristic

The indicator handles the case of no translation invariants. Otherwise
a line in those invariants gives the index bound. Comparing the affine
subgroup of PSL₂ with the translations detects a degree attaining it.
-/

section

open TruthMines.Core.NumberTheory Artin Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [Fintype F]
    [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]

attribute [local instance] finite_projective

omit [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)] in
private theorem affine_index :
    (additive F ⊔ (dilate F).range).index = Fintype.card F + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(additive F ⊔ (dilate F).range : Subgroup _)))
  rw [card_mul_index,card_PGL₂,card_SL₂,sup_comm,← Nat.card_congr dilate_pair.equiv,Nat.card_prod,
    card_dilate,card_additive,mul_comm (Fintype.card F)]

theorem degree_le (hq : Fintype.card F % 2 = 1) (i : Irr ℂ PGL(2,F)) :
    i.rep.dim ≤ Fintype.card F + 1 := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  rcases Nat.eq_zero_or_pos ((cosetRep (additive F)).mult i) with h | h
  · have := codimension_le (two_ne hq) i
    omega
  · rw [← affine_index]
    exact affine_degree dilate_pair.normalizes i h

private theorem affine_kernel (i : Irr ℂ PGL(2,F))
    (h : (cosetRep (additive F)).mult i = i.rep.dim) :
    (cosetRep (squareTorus F ⊔ additive F)).mult i = i.rep.dim := by
  rw [mult,pair_comm,cosetRep,pair_perm] at h
  have he : (i.rep.restrict (additive F)).ρ.invariants = ⊤ :=
    Submodule.eq_top_of_finrank_eq h
  have hk : additive F ≤ i.rep.ρ.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    have hx : x ∈ (i.rep.restrict (additive F)).ρ.invariants := by rw [he]; trivial
    exact hx ⟨g,hg⟩
  let K := i.rep.ρ.ker.comap (project F)
  have ht (x : F) : upper 1 x ∈ K := hk (mem_additive.mpr ⟨x,rfl⟩)
  have hm := Subgroup.Normal.conj_mem (inferInstance : K.Normal) _ (ht 1) (anti 1)
  have hc : (anti (1:Fˣ) * upper (1:Fˣ) 1 * (anti (1:Fˣ))⁻¹) 1 0 ≠ 0 := by
    change ((anti (1:Fˣ)).val * (upper (1:Fˣ) 1).val * (anti (1:Fˣ)).val.adjugate) 1 0 ≠ 0
    simp [anti,upper,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hK := generated_by_translations ht hm hc
  rw [mult,pair_comm,cosetRep]
  apply pair_perm_of_le_ker
  refine sup_le ?_ hk
  intro g hg
  obtain ⟨a,rfl⟩ := mem_squareTorus.mp hg
  exact show upper a 0 ∈ K by rw [hK]; trivial

private theorem affine_parity (hq : Fintype.card F % 2 = 1) (i : Irr ℂ PGL(2,F)) :
    2 ∣ ((cosetRep (additive F)).mult i : ℤ) - (cosetRep (squareTorus F ⊔ additive F)).mult i := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨D,_,_,_,he⟩ := reflection_extension weyl_square (squareTorus F) weyl_outside
    weyl_inverts weyl_conjugate
  have hh := mult_identity D ⊥ (zpowers (weyl F)) (squareTorus F) 2 1 2 1
    (fun g => by rw [he,← involution_transport weyl_square weyl_ne]; omega) i
  have hf := mult_identity (squareTorus F) (additive F) ⊥ (squareTorus F ⊔ additive F)
    (Nat.card (squareTorus F)) 1 1 (Nat.card (squareTorus F)) (fun g => by
      simpa only [one_mul] using square_pair.relation g) i
  obtain ⟨w, hw⟩ := dilate_pair.divides_mult i
  rw [card_dilate, Int.natCast_sub Fintype.card_pos,Nat.cast_one] at hw
  have ht : (Fintype.card F:ℤ)-1 = 2 * Nat.card (squareTorus F) := by
    have := card_square hq
    omega
  rw [ht,mul_assoc] at hw
  have hi : 2 ∣ ((cosetRep (⊥ : Subgroup PGL(2,F))).mult i : ℤ) - (cosetRep (additive F)).mult i :=
    ⟨_, hw⟩
  have hv : ((cosetRep (squareTorus F)).mult i : ℤ) -
      (cosetRep (squareTorus F ⊔ additive F)).mult i = 2*w := by
    apply mul_left_cancel₀ (show (Nat.card (squareTorus F):ℤ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
    rw [mul_sub,← mul_assoc, mul_comm _ (2:ℤ),mul_assoc,← hw]
    zify at hf
    omega
  omega

theorem exists_maximum (hq : Fintype.card F % 2 = 1) (hl : 3 < Fintype.card F) :
    ∃ i : Irr ℂ PGL(2,F), i.rep.dim = Fintype.card F + 1 := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  have hc : Nat.card (additive F) < Nat.card ↥(squareTorus F ⊔ additive F : Subgroup _) := by
    rw [card_additive,card_square_affine]
    have := card_square hq
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < Nat.card (squareTorus F) by omega)
      (Fintype.card_pos (α := F))
  obtain ⟨i,hi⟩ := exists_mult_gt hc
  have hp := affine_parity hq i
  have hn := coset_antitone (show (⊥ : Subgroup PGL(2,F)) ≤ additive F from bot_le) i
  rw [regular_mult] at hn
  have hh : (cosetRep (additive F)).mult i < i.rep.dim :=
    lt_of_le_of_ne hn (fun h => hi.ne ((affine_kernel i h).trans h.symm))
  have hd := dilate_pair.divides_mult i
  rw [regular_mult,card_dilate] at hd
  have := Int.le_of_dvd (sub_pos.mpr (Int.ofNat_lt.mpr hh)) hd
  have := degree_le hq i
  exact ⟨i,by omega⟩

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## A positive proportion at order q + 1 when q is one modulo four

Let m be the order upstairs, a the order for the translations,
b the order for the square affine group, e the order for a split
involution and l the order for the projective special linear group.
The quantity b + m − 2e − 2l is at most a − b by the affine comparison,
and at most 2(m − a)/(q − 1) by the nonsplit dihedral comparison.
The parity of a − b is essential for the last unit in the threshold.
-/

section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

attribute [local instance] finite_projective square_comm

private theorem combine {q : ℕ} (hq : 1 < q) {m a b c r e l n : ℤ}
    (h : ProjectiveOrders q m a b c r) (hl : 0 ≤ l)
    (he : m - a ≤ 2*(e-b)) (hn : m ≤ 2*e + n)
    (ht : ∀ w : ℤ, m = a + ((q:ℤ)-1)*w → c+n = 4*w + 2*l) :
    ((q:ℤ)+1)*(b+m-2*e-2*l) ≤ 2 * (if ((q:ℤ)+1) ≤ m then m else 0) := by
  obtain ⟨hb,ha,_,hp,w,hw,hm,hc⟩ := h
  have hh := ht w hm
  let d := b+m-2*e-2*l
  have hd : d ≤ a-b := by unfold d; omega
  have hw' : d ≤ 2*w := by unfold d; omega
  have hu := mul_le_mul_of_nonneg_left hw' (show (0:ℤ) ≤ q-1 by omega)
  split
  · change ((q:ℤ)+1)*d ≤ 2*m
    linear_combination hu + 2*hd + 2*hb - 2*hm
  · have hd' : d ≤ 0 := by
      by_contra! h
      have := le_mul_of_one_le_right (show (0:ℤ) ≤ q-1 by omega) (show 1 ≤ w by omega)
      omega
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hd'

include hρ

theorem affine_comparison {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2:F) ≠ 0) (s : ℂ) :
    multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (additive F)) s ≤
      2 * (multiplicity (subfield ρ (zpowers (spin i))) s -
        multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s) := by
  have he : zpowers (spin i) ≤ squareTorus F := zpowers_le.mpr (spin_mem _)
  have hp : FrobeniusPair (zpowers (spin i)) (additive F) :=
    ⟨he.trans square_pair.normalizes,fun _ _ hc => square_pair.free (he hc)⟩
  rw [hp.loss ρ hρ, spin_card hi h₂, Nat.cast_ofNat]
  have hb := adjoin_intermediate ρ hρ square_pair.normalizes
    (J := zpowers (spin i) ⊔ additive F) le_sup_right
    (sup_le (he.trans le_sup_right) le_sup_left) s
  rw [sup_comm (additive F)] at hb
  omega

theorem square_minorant (hq : Fintype.card F % 2 = 1) {i : Fˣ}
    (hi : (i : F)^2 = -1) (s : ℂ) :
    ((Fintype.card F:ℤ)+1) * (multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s +
      multiplicity M s - 2 * multiplicity (subfield ρ (zpowers (spin i))) s -
      2 * multiplicity (subfield ρ (project F).range) s) ≤
        2 * large (Fintype.card F + 1) (multiplicity M) s := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F := F)
    (by intro h; rw [FiniteField.even_card_of_char_two h] at hq; omega)
  obtain ⟨D,_,he⟩ := reflection_difference ρ hρ (spin_square hi)
    ((normTorus d).map (project F)) (spin_outside hi (two_ne hq)) (spin_inverts hi)
    (spin_conjugate hi (two_ne hq)) s
  rw [← subfield_bot_multiplicity ρ,large,Nat.cast_add,Nat.cast_one]
  apply combine (n := multiplicity (subfield ρ ((normTorus d).map (project F))) s)
    Fintype.one_lt_card (projective_orders ρ hρ hq s) (multiplicity_nonneg _ _)
    (affine_comparison ρ hρ hi (two_ne hq) s)
  · have := multiplicity_nonneg (subfield ρ D) s
    omega
  · exact fun _ => torus_orders (ClassAverages.orders ρ hρ s) hq hd

theorem square_certificate (hq : Fintype.card F % 4 = 1) :
    1 / (Fintype.card F : ℝ) ≤ certifiedDensity M (Fintype.card F + 1) := by
  obtain ⟨u, hu⟩ := FiniteField.isSquare_neg_one_iff (F := F) |>.mpr (by omega)
  let i := Units.mk0 u (show u ≠ 0 by rintro rfl; simp at hu)
  have hi : (i : F)^2 = -1 := by rw [sq]; exact hu.symm
  have ho : Fintype.card F % 2 = 1 := by omega
  have hf := HasMass.fixedField ρ hρ
  have ha := ((((hf (squareTorus F ⊔ additive F)).add (HasMass.zeta M)).sub
    ((hf (zpowers (spin i))).mul 2)).sub ((hf (project F).range).mul 2)).mul (Fintype.card F+1)
  have hh := ha.certify M (by decide : 0 < 2) (n := Fintype.card F + 1) (by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using square_minorant ρ hρ ho hi)
  have ht : (Fintype.card F : ℝ) = 2 * Nat.card (squareTorus F) + 1 := by
    exact_mod_cast (card_square ho).symm
  have hp : (Nat.card (project F).range : ℝ) =
      (Fintype.card F : ℝ) * (Fintype.card F - (1:ℝ)) * (Fintype.card F + 1) / 2 := by
    rw [eq_div_iff (by norm_num),mul_comm]
    have := congrArg (fun x : ℕ => (x : ℝ)) (card_project ho)
    simpa [Nat.cast_sub Fintype.card_pos] using this
  have hu : (0 : ℝ) < Nat.card (squareTorus F) := by exact_mod_cast Nat.card_pos
  have hd : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  rw [card_square_affine,spin_card hi (two_ne ho),Nat.cast_mul,Nat.cast_add,Nat.cast_one,hp] at hh
  push_cast at hh
  refine le_trans (le_of_eq ?_) hh
  rw [ht,add_sub_cancel_right]
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Orders at least q + 1 in characteristic three

When the order at the translations equals the order upstairs, the
tetrahedron forces equality at the Weyl element. Reflection then
gives equality at the torus. Thus any positive difference between
the translation and affine orders costs at least q − 1 upstairs in
addition to the translation order, which must be at least two.
-/

section

open Filter Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [CharP F 3] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

attribute [local instance] finite_projective additive_comm

theorem ternary_odd : Fintype.card F % 2 = 1 := by
  obtain ⟨k,_,he⟩ := FiniteField.card F 3
  rw [he,← Nat.odd_iff]
  exact (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow

include hρ in
theorem translation_weyl (s : ℂ) :
    multiplicity (subfield ρ (additive F)) s ≤
      multiplicity (subfield ρ (zpowers (weyl F))) s := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨y,h⟩ := translation_frame (F := F)
  refine le_trans ?_ (h.rotation_le ρ hρ s)
  obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
  apply hv.abelian (zpowers_le.mpr (mem_additive.mpr ⟨1,rfl⟩))
  intro x y
  rw [mul_comm' x y,div_self']
  exact one_mem _

theorem ProjectiveOrders.ternary {q : ℕ} (hq : 1 < q) {m a b c r : ℤ}
    (h : ProjectiveOrders q m a b c r) (ha : a ≤ r) (hp : b < a) :
    (q : ℤ) + 1 ≤ m := by
  obtain ⟨hb,_,hr,he,w,hw,hm,hc⟩ := h
  have hw' : 1 ≤ w := by
    by_contra! h
    have hz : w = 0 := by omega
    rw [hz,mul_zero] at hm
    omega
  have ht := le_mul_of_one_le_right (show (0:ℤ) ≤ q-1 by omega) hw'
  omega

include hρ

theorem ternary_minorant (s : ℂ) :
    multiplicity (subfield ρ (additive F)) s -
      multiplicity (subfield ρ (squareTorus F ⊔ additive F)) s ≤
        large (Fintype.card F + 1) (multiplicity M) s := by
  rw [← subfield_bot_multiplicity ρ]
  have h := projective_orders ρ hρ ternary_odd s
  have hr := translation_weyl ρ hρ s
  have hl := fixed_le_top ρ hρ (additive F) s
  have hb := h.nonneg
  have he := h.ternary Fintype.one_lt_card hr
  unfold large
  split <;> omega

theorem ternary_certificate :
    ((Fintype.card F : ℝ)-3) / (Fintype.card F * ((Fintype.card F : ℝ)-1)) ≤
      certifiedDensity M (Fintype.card F + 1) := by
  have hf := HasMass.fixedField ρ hρ
  have hh := ((hf (additive F)).sub (hf (squareTorus F ⊔ additive F))).certify M
    Nat.one_pos (n := Fintype.card F + 1) (by simpa using ternary_minorant ρ hρ)
  have ht : (Fintype.card F : ℝ) = 2 * Nat.card (squareTorus F) + 1 := by
    exact_mod_cast (card_square (F := F) ternary_odd).symm
  have hu : (0 : ℝ) < Nat.card (squareTorus F) := by exact_mod_cast Nat.card_pos
  have hd : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  rw [card_square_affine,card_additive,Nat.cast_mul,Nat.cast_one,one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [ht,add_sub_cancel_right]
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Large orders for odd projective linear groups

The two certificates apply respectively when the split torus in PSL₂
contains an involution and when a nontrivial translation has order three.
They give both weighted lower proportions and separated critical zeros.
-/

section

open Filter TruthMines.Core.NumberTheory ERH Artin
open scoped MatrixGroups

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

/-- At the threshold q+1, the stronger lower bound 1/q applies for q = 1 mod 4. -/
theorem projective_square (hq : Fintype.card F % 4 = 1) {Z : ℂ → ℂ}
    (hZ : IsDedekindZeta M Z) :
    1 / (Fintype.card F : ℝ) ≤ liminf (proportion M (Fintype.card F + 1)) atTop ∧
      Frequent Z (Fintype.card F + 1) := by
  have hc := square_certificate ρ hρ hq
  have hp := Fintype.card_pos (α := F)
  exact ⟨hc.trans (certified_le _ _),frequent_of_certified _ hZ (lt_of_lt_of_le (by positivity) hc)⟩

/-- In characteristic three the tetrahedral comparison also works when q = 3 mod 4. -/
theorem projective_ternary [CharP F 3] (hq : 3 < Fintype.card F)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z) :
    ((Fintype.card F : ℝ)-3) / (Fintype.card F * ((Fintype.card F : ℝ)-1)) ≤
      liminf (proportion M (Fintype.card F + 1)) atTop ∧ Frequent Z (Fintype.card F + 1) := by
  have hc := ternary_certificate ρ hρ
  have h₃ : (3:ℝ) < Fintype.card F := by exact_mod_cast hq
  have h₁ : (1:ℝ) < Fintype.card F := lt_trans (by norm_num) h₃
  refine ⟨hc.trans (certified_le _ _),frequent_of_certified _ hZ (lt_of_lt_of_le ?_ hc)⟩
  exact div_pos (sub_pos.mpr h₃) (mul_pos (zero_lt_one.trans h₁) (sub_pos.mpr h₁))

omit hρ in
private theorem lower_threshold {Z : ℂ → ℂ} {m n : ℕ} (hm : m ≤ n) (h : Frequent Z n) :
    Frequent Z m := by
  have hh {z : ℂ} (hz : CriticalZero Z n z) : CriticalZero Z m z :=
    ⟨hz.1,hz.2.1,le_trans (by exact_mod_cast hm) hz.2.2⟩
  obtain ⟨⟨c,hc,he⟩,⟨A,b,hA,hb,hs⟩⟩ := h
  refine ⟨⟨c,hc,?_⟩,⟨A,b,hA,hb,?_⟩⟩
  · filter_upwards [he] with T ht
    obtain ⟨S,hS,hsp,hz⟩ := ht
    exact ⟨S,hS,hsp,fun z hz' => ⟨(hz z hz').1,hh (hz z hz').2⟩⟩
  · filter_upwards [hs] with t ht
    obtain ⟨S,hz,hS⟩ := ht
    exact ⟨S,fun z hz' => ⟨(hz z hz').1,hh (hz z hz').2⟩,hS⟩

/-- The order bound applies to each irreducible degree, including the maximum. -/
theorem frequent_irreducible [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]
    (hq : 3 < Fintype.card F) (hf : Fintype.card F % 4 = 1 ∨ ringChar F = 3)
    (i : Irr ℂ PGL(2,F)) {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z) : Frequent Z i.rep.dim := by
  rcases hf with he|he
  · exact lower_threshold (degree_le (by omega) i) (projective_square ρ hρ he hZ).2
  · let : CharP F 3 := by rw [← he]; infer_instance
    exact lower_threshold (degree_le ternary_odd i) (projective_ternary ρ hρ hq hZ).2

end TruthMines.ZetaMultiplicity.Odd

end
