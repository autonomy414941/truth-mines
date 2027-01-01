module

public import TruthMines.Results.ZetaMultiplicity.Heilbronn
import all TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.LinearCore
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tetrahedral Subgroups and Primitive Actions in Odd PSL₂

Trace-zero conjugacy, double cosets, projective dihedral and tetrahedral subgroups, axis orbits, exceptional orbits, generation, primitive extensions, and maximal tetrahedral stabilizers.
-/

@[expose] public noncomputable section
/-!
## A finite action detecting semisimple elements of PSL₂

Use the conjugation action on trace-zero matrices with determinant
one or a specified nonsquare. Each nondegenerate line of trace-zero
matrices has exactly two representatives. This lets us count exceptional
orbits without extending the scalar field.
-/

section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

abbrev Mat₂ (F : Type*) := Matrix (Fin 2) (Fin 2) F

/-- Two possible normalizations of the determinant, one per square class. -/
@[ext] structure Axis (d : F) where
  val : Mat₂ F
  trace_zero : val.trace = 0
  norm : val.det = 1 ∨ val.det = d

namespace Axis

variable {d : F}

instance [Finite F] : Finite (Axis d) :=
  Finite.of_injective Axis.val fun _ _ h => Axis.ext h

def action (d : F) : SL(2,F) →* Function.End (Axis d) where
  toFun g x := ⟨g.val * x.val * (g⁻¹).val, by
    rw [trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, x.trace_zero], by
    rw [det_mul, det_mul, g.property, (g⁻¹).property, one_mul, mul_one]
    exact x.norm⟩
  map_one' := by
    funext x
    apply Axis.ext
    change (1 : SL(2,F)).val * x.val * ((1 : SL(2,F))⁻¹).val = x.val
    simp
  map_mul' := by
    intro g h
    funext x
    apply Axis.ext
    change (g*h).val * x.val * ((g*h)⁻¹).val = g.val * (h.val * x.val * (h⁻¹).val) * (g⁻¹).val
    simp [mul_assoc]

theorem central (d : F) : Subgroup.center SL(2,F) ≤ (action d).ker := by
  intro g hg
  have he : g ∈ (proj F).ker := by
    change g ∈ (QuotientGroup.mk' _).ker
    rwa [QuotientGroup.ker_mk']
  rw [MonoidHom.mem_ker]
  rcases proj_ker.mp he with rfl | rfl
  · exact map_one _
  funext x
  apply Axis.ext
  change (-1 : SL(2,F)).val * x.val * ((-1 : SL(2,F))⁻¹).val = x.val
  simp

instance : MulAction PSL(2,F) (Axis d) :=
  MulAction.ofEndHom (QuotientGroup.lift _ (action d) (central d))

theorem fixed_iff (g : SL(2,F)) (x : Axis d) :
    proj F g • x = x ↔ g.val * x.val = x.val * g.val := by
  change (action d g) x = x ↔ _
  rw [Axis.ext_iff]
  change g.val * x.val * (g⁻¹).val = x.val ↔ _
  constructor
  · intro h
    have hh := congrArg (· * g.val) h
    rwa [mul_assoc _ (g⁻¹).val, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, mul_one] at hh
  · intro h
    rw [h, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, mul_one]

end Axis

/-- Twice the traceless component of the matrix. -/
def direction (g : SL(2,F)) : Mat₂ F := (2 : F) • g.val - g.val.trace • (1 : Mat₂ F)

@[simp] theorem direction_trace (g : SL(2,F)) : (direction g).trace = 0 := by
  simp [direction, trace_smul, trace_one, mul_comm]

theorem direction_det (g : SL(2,F)) : (direction g).det = 4 - g.val.trace ^ 2 := by
  have he : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := (det_fin_two _).symm.trans g.property
  simp [direction, det_fin_two, trace_fin_two]
  linear_combination 4 * he

theorem direction_comm (g : SL(2,F)) : g.val * direction g = direction g * g.val := by
  simp [direction, mul_sub, sub_mul]

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## AxisPair
-/

section

/-! # The two fixed axes of an element with nonzero discriminant -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

private theorem lower_entry {a : Mat₂ F} (h : a.trace = 0) : a 1 1 = -a 0 0 := by
  rw [trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

theorem trace_zero_square {a : Mat₂ F} (h : a.trace = 0) :
    a * a = (-a.det) • (1 : Mat₂ F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, lower_entry h] <;> ring

private theorem anti_comm {a b : Mat₂ F} (ha : a.trace = 0) (hb : b.trace = 0) :
    a*b + b*a = (a*b).trace • (1 : Mat₂ F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, trace_fin_two, Fin.sum_univ_two, lower_entry ha, lower_entry hb] <;> ring

private theorem proportional_axis (h₂ : (2 : F) ≠ 0) {a b : Mat₂ F} (ha : a.trace = 0)
    (hb : b.trace = 0) (hn : a.det ≠ 0) (hc : a*b = b*a) : ∃ t : F, b = t • a := by
  have he := congrArg (a * ·) (anti_comm ha hb)
  rw [← hc, mul_add, ← mul_assoc, trace_zero_square ha, Matrix.smul_mul, one_mul,
    Matrix.mul_smul, mul_one, ← add_smul, ← two_mul] at he
  refine ⟨(2 * -a.det)⁻¹ * (a*b).trace, ?_⟩
  rw [mul_smul, ← he, inv_smul_smul₀ (mul_ne_zero h₂ (neg_ne_zero.mpr hn))]

namespace Axis

variable {d : F}

theorem det_ne (hd : ¬ IsSquare d) (x : Axis d) : x.val.det ≠ 0 := by
  rcases x.norm with h | h
  · rw [h]; exact one_ne_zero
  · exact fun he => hd ⟨0, by rw [← h, he, mul_zero]⟩

private theorem normalized (hd : ¬ IsSquare d) {x y : Axis d} {c : F}
    (hc : y.val = c • x.val) : c ^ 2 = 1 := by
  have he : y.val.det = c^2 * x.val.det := by rw [hc, det_smul, Fintype.card_fin]
  rcases x.norm with h | h <;> rcases y.norm with k | k <;> rw [h, k] at he
  · simpa using he.symm
  · have hh : IsSquare d := ⟨c, by simpa [sq] using he⟩
    contradiction
  · have hh : IsSquare d := by
      refine ⟨c⁻¹, ?_⟩
      have hn : c ≠ 0 := by rintro rfl; simp at he
      rw [← sq, inv_pow]
      field_simp
      simpa only [mul_comm] using he.symm
    contradiction
  · exact mul_right_cancel₀ (h ▸ det_ne hd x) (he.symm.trans (one_mul _).symm)

private theorem normalize [Fintype F] (hd : ¬ IsSquare d) {a : Mat₂ F}
    (ha : a.trace = 0) (hn : a.det ≠ 0) :
    ∃ (x : Axis d) (c : F), c ≠ 0 ∧ x.val = c • a := by
  have hd' : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  obtain ⟨e, he, he', hs⟩ : ∃ e : F, e ≠ 0 ∧ (e = 1 ∨ e = d) ∧ IsSquare (e * a.det) := by
    by_cases h : IsSquare a.det
    · exact ⟨1, one_ne_zero, Or.inl rfl, by simpa⟩
    refine ⟨d, hd', Or.inr rfl, (quadraticChar_one_iff_isSquare (mul_ne_zero hd' hn)).mp ?_⟩
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hd,
      quadraticChar_neg_one_iff_not_isSquare.mpr h, neg_mul_neg, one_mul]
  obtain ⟨u, hu⟩ := hs
  have hun : u ≠ 0 := by
    rintro rfl
    exact mul_ne_zero he hn (hu.trans (zero_mul 0))
  refine ⟨⟨(u/a.det) • a, by rw [trace_smul, ha, smul_zero], ?_⟩, _, div_ne_zero hun hn, rfl⟩
  have h : ((u/a.det) • a).det = e := by
    rw [det_smul, Fintype.card_fin]
    field_simp
    linear_combination -hu
  rwa [h]

theorem fixed_pair [Fintype F] (h₂ : (2 : F) ≠ 0) (hd : ¬ IsSquare d)
    {g : SL(2,F)} (hg : (direction g).det ≠ 0) :
    Nat.card {x : Axis d // proj F g • x = x} = 2 := by
  obtain ⟨x, c, hc, hx⟩ := normalize hd (direction_trace g) hg
  have he : g.val * x.val = x.val * g.val := by
    rw [hx, Matrix.mul_smul, Matrix.smul_mul, direction_comm]
  let y : Axis d := ⟨-x.val, by simp [x.trace_zero], by
    simpa [det_neg, Fintype.card_fin] using x.norm⟩
  have hxy : x ≠ y := by
    intro h
    have hh : x.val = -x.val := congrArg Axis.val h
    have hz : (2 : F) • x.val = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hh
    exact det_ne hd x (by rw [(smul_eq_zero.mp hz).resolve_left h₂, det_zero])
  have hy : proj F g • y = y := by
    rw [fixed_iff]
    change g.val * -x.val = -x.val * g.val
    rw [mul_neg, neg_mul, he]
  let f : Bool → {u : Axis d // proj F g • u = u} :=
    fun b => if b then ⟨x, (fixed_iff _ _).mpr he⟩ else ⟨y, hy⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      replace h := congrArg Subtype.val h
      cases a <;> cases b <;> first | rfl | exact (hxy h).elim | exact (hxy h.symm).elim
    · rintro ⟨v, hv⟩
      rw [fixed_iff] at hv
      have hh : x.val * v.val = v.val * x.val := by
        rw [hx, Matrix.smul_mul, Matrix.mul_smul]
        simp [direction, mul_sub, sub_mul, hv]
      obtain ⟨t, ht⟩ := proportional_axis h₂ x.trace_zero v.trace_zero (det_ne hd x) hh
      have hh' : t^2 = (1 : F)^2 := by rw [one_pow]; exact normalized hd ht
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh' with rfl | rfl
      · exact ⟨true, Subtype.ext (Axis.ext (by change x.val = v.val; rw [ht, one_smul]))⟩
      · exact ⟨false, Subtype.ext (Axis.ext (by change -x.val = v.val; rw [ht, neg_one_smul]))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (by simp)

end Axis
end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Exceptional orbits in a two-fixed-point action

Suppose each nonidentity element of a finite group fixes precisely two
points on a finite set and there is no orbit of size one or two.
Counting incident pairs gives three exceptional orbits and forces the
group order to be 12, 24 or 60.
-/

section

open Finset MulAction
open scoped Classical

namespace TruthMines.ZetaMultiplicity

private lemma options {m a : ℕ} (h : a ∣ m) (hl : a < m) :
    2*a = m ∨ 3*a = m ∨ 4*a = m ∨ 5*a = m ∨ 6*a ≤ m := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k < 6
  · interval_cases k <;> omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)))))

private theorem three_sizes {m a b c : ℕ} (ha : 3 ≤ a ∧ a ∣ m ∧ a < m)
    (hb : 3 ≤ b ∧ b ∣ m ∧ b < m) (hc : 3 ≤ c ∧ c ∣ m ∧ c < m)
    (he : a + b + c = m + 2) : m = 12 ∨ m = 24 ∨ m = 60 := by
  have ha' := options ha.2.1 ha.2.2
  have hb' := options hb.2.1 hb.2.2
  have hc' := options hc.2.1 hc.2.2
  omega

private theorem exceptional {ι : Type*} (S : Finset ι) (s : ι → ℕ) {m : ℕ} (hm : 3 ≤ m)
    (hs : ∀ i ∈ S, 3 ≤ s i ∧ s i ∣ m ∧ s i < m)
    (ht : ∑ i ∈ S, (m - s i) = (m-1)*2) :
    m = 12 ∨ m = 24 ∨ m = 60 := by
  have h₁ : S.card ≤ 3 := by
    have hh : ∑ _i ∈ S, m ≤ ∑ i ∈ S, 2 * (m - s i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨_, h, hl⟩ := hs i hi
      have := options h hl
      omega
    rw [sum_const, smul_eq_mul, ← mul_sum, ht] at hh
    by_contra! h
    have := Nat.mul_le_mul_right m (show 4 ≤ S.card by omega)
    omega
  have h₂ : 3 ≤ S.card := by
    have hh := sum_le_card_nsmul S (fun i => m - s i) (m-3) (fun i hi =>
      Nat.sub_le_sub_left (hs i hi).1 m)
    rw [ht, smul_eq_mul] at hh
    by_contra! h
    have := Nat.mul_le_mul_right (m-3) (show S.card ≤ 2 by omega)
    omega
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp (h₁.antisymm h₂)
  have ha := hs a (by simp)
  have hb := hs b (by simp)
  have hc := hs c (by simp)
  simp [hab, hac, hbc] at ht
  exact three_sizes ha hb hc (by omega)

theorem two_fixed_orders (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    (hm : 3 ≤ Nat.card G) (hf : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (ho : ∀ x : X, 3 ≤ Nat.card (orbit G x)) :
    Nat.card G = 12 ∨ Nat.card G = 24 ∨ Nat.card G = 60 := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype X := Fintype.ofFinite X
  let Ω := orbitRel.Quotient G X
  let m := Fintype.card G
  let s : Ω → ℕ := fun w => Fintype.card (orbit G w.out)
  have hm' : 3 ≤ m := by rwa [Nat.card_eq_fintype_card] at hm
  have hc : ∀ w : Ω, 3 ≤ s w ∧ s w ∣ m := by
    intro w
    refine ⟨?_, Fintype.card (stabilizer G w.out), ?_⟩
    · simpa only [s, Nat.card_eq_fintype_card] using ho w.out
    · exact (card_orbit_mul_card_stabilizer_eq_card_group G w.out).symm
  have hh : ∑ w : Ω, s w = Fintype.card X := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits G X), Fintype.card_sigma]
  have hb : Fintype.card X + (m-1)*2 = Fintype.card Ω * m := by
    have he := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    rw [← add_sum_erase _ _ (mem_univ (1 : G))] at he
    have ht : fixedBy X (1 : G) = Set.univ := by ext; simp
    have hs : ∑ g ∈ univ.erase (1 : G), Fintype.card (fixedBy X g) = (m-1)*2 := by
      rw [sum_congr rfl (g := fun _ => 2) (fun g hg => by
        simpa only [Nat.card_eq_fintype_card] using hf g (mem_erase.mp hg).1),
        sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
    rw [hs] at he
    have ht' : Fintype.card (fixedBy X (1 : G)) = Fintype.card X := by
      rw [← Nat.card_eq_fintype_card, ht, Nat.card_univ, Nat.card_eq_fintype_card]
    rwa [ht'] at he
  rw [Nat.card_eq_fintype_card]
  apply exceptional (univ.filter (fun w : Ω => s w < m)) s hm'
  · intro w hw
    exact ⟨(hc w).1, (hc w).2, (mem_filter.mp hw).2⟩
  rw [sum_filter]
  have he : ∑ w : Ω, (if s w < m then m - s w else 0) = ∑ w : Ω, (m - s w) := by
    refine sum_congr rfl fun w _ => ?_
    split <;> omega
  rw [he]
  have hd : (∑ w : Ω, (m - s w)) + (∑ w : Ω, s w) = Fintype.card Ω * m := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => m) (fun w _ =>
      Nat.sub_add_cancel (Nat.le_of_dvd (by omega) (hc w).2)), sum_const, card_univ, smul_eq_mul]
  rw [hh] at hd
  omega

end TruthMines.ZetaMultiplicity

end

/-!
## Primitive extensions from a finite group action

The base field is the field of invariants of the action. All fields are
regarded as subfields of the given number field. No normality of that
number field over the rationals is needed.
-/

section

open IntermediateField NumberField

namespace TruthMines.ZetaMultiplicity

variable {M G : Type} [Field M] [NumberField M] [Group G]
  (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

theorem base_le (H : Subgroup G) : subfield ρ ⊤ ≤ subfield ρ H :=
  fixedField_le (Subgroup.map_mono le_top)

private theorem galois_above {E : IntermediateField ℚ M} (h : subfield ρ ⊤ ≤ E) :
    IsGalois E M := by
  let K := subfield ρ ⊤
  let := (inclusion h).toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsGalois K M := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [show Module.finrank K M = Nat.card ((⊤ : Subgroup G).map ρ) from
      finrank_fixedField_eq_card _]
    exact Nat.card_congr (subgroupEquivAlgEquiv _).symm.toEquiv
  exact IsGalois.tower_top_of_isGalois K E M

private theorem fixed_again {E : IntermediateField ℚ M} (h : subfield ρ ⊤ ≤ E) :
    subfield ρ (E.fixingSubgroup.comap ρ) = E := by
  have : IsGalois E M := galois_above ρ h
  have he : E.fixingSubgroup ≤ ρ.range := by
    have hh := fixingSubgroup_le h
    rwa [subfield, fixingSubgroup_fixedField, ← MonoidHom.range_eq_map] at hh
  rw [subfield, Subgroup.map_comap_eq, inf_eq_right.mpr he]
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq' ((IntermediateField.le_iff_le _ _).mpr le_rfl)
  rw [finrank_fixedField_eq_card, Nat.card_congr E.fixingSubgroupEquiv.toEquiv]
  exact (IsGalois.card_aut_eq_finrank E M).symm

include hρ

private theorem subgroup_again (H : Subgroup G) :
    (subfield ρ H).fixingSubgroup.comap ρ = H := by
  rw [subfield, fixingSubgroup_fixedField, Subgroup.comap_map_eq_self_of_injective hρ]

/-- There are no fields strictly between the two displayed subfields. -/
theorem primitive_of_maximal {H : Subgroup G} (hH : IsCoatom H) :
    subfield ρ ⊤ ⋖ subfield ρ H := by
  have hi := subgroup_again ρ hρ
  constructor
  · apply lt_of_le_of_ne (base_le ρ H)
    intro he
    exact hH.1 (by rw [← hi H, ← he, hi])
  intro E h₁ h₂
  have hh : H < E.fixingSubgroup.comap ρ := by
    apply lt_of_le_of_ne
    · rw [← hi H]
      exact Subgroup.comap_mono (fixingSubgroup_le h₂.le)
    · intro he
      exact h₂.ne (by rw [he, fixed_again ρ h₁.le])
  exact h₁.ne (by rw [← hH.2 _ hh, fixed_again ρ h₁.le])

/-- An automorphism over the base sends some element outside the subfield. -/
theorem conjugate_outside {H : Subgroup G} (hn : ¬ H.Normal) :
    ∃ (g : G) (x : subfield ρ H), ρ g x ∉ subfield ρ H := by
  by_contra! h
  apply hn
  constructor
  intro n hn g
  rw [← subgroup_again ρ hρ H, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have he := (mem_fixedField_iff (H.map ρ) _).mp (h g⁻¹ ⟨x, hx⟩) (ρ n)
    (Subgroup.mem_map_of_mem ρ hn)
  change ρ n (ρ g⁻¹ x) = ρ g⁻¹ x at he
  rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, he, ← AlgEquiv.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

/-- Non-normal stabilizers give extensions which are not normal. -/
theorem not_normal_of_action {H : Subgroup G} (hn : ¬ H.Normal) :
    letI := (inclusion (base_le ρ H)).toAlgebra
    ¬ Normal (subfield ρ ⊤) (subfield ρ H) := by
  let := (inclusion (base_le ρ H)).toAlgebra
  intro h
  have : IsScalarTower (subfield ρ ⊤) (subfield ρ H) M :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨g, x, hx⟩ := conjugate_outside ρ hρ hn
  let σ : Gal(M/subfield ρ ⊤) := subgroupEquivAlgEquiv _ ⟨ρ g,
    Subgroup.mem_map_of_mem ρ (Subgroup.mem_top g)⟩
  let y := σ.restrictNormal (subfield ρ H) x
  have he : (y : M) = ρ g x := σ.restrictNormal_commutes (subfield ρ H) x
  apply hx
  rw [← he]
  exact y.property

end TruthMines.ZetaMultiplicity

end

/-!
## A tetrahedral subgroup from two involutions and a rotation

The rotation cycles the three nonidentity elements of the four group.
Each of the other two cosets is a conjugacy class inside the subgroup.
This gives the class sum without an appeal to a character table.
-/

section

open Finset Subgroup
open scoped Classical Pointwise

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {G : Type*} [Group G]

namespace Frame

variable {x y r : G} (h : Frame x y r)

include h

theorem order : orderOf r = 3 := by
  apply orderOf_eq_prime h.cube
  intro hr
  have he := h.second
  rw [hr, one_mul, mul_one] at he
  exact h.nontrivial (mul_right_cancel (he.symm.trans (one_mul y).symm))

theorem rotate :
    y * y = 1 ∧ y * x = x * y ∧ r * (x*y) = x * r := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  have hz : IsConj x (x*y) := hy.trans ⟨toUnits r, h.second⟩
  have inv {a : G} (he : IsConj x a) : a⁻¹ = a := by
    have hh := IsConj.pow 2 he
    rw [sq, sq, h.square, isConj_one_right] at hh
    exact inv_eq_of_mul_eq_one_right hh
  have hh : y*x = x*y := by
    simpa only [mul_inv_rev, inv (IsConj.refl x), inv hy] using inv hz
  have hy' : y*y = 1 := by simpa only [inv hy] using inv_mul_cancel y
  refine ⟨hy', hh, ?_⟩
  rw [← mul_assoc, h.first, mul_assoc, h.second, ← mul_assoc, ← mul_assoc, hh,
    mul_assoc x y y, hy', mul_one]

theorem conj (v : G) (hv : v = 1 ∨ v = x ∨ v = y ∨ v = x*y) :
    IsConj r (v*r) ∧ IsConj (r^2) (v*r^2) := by
  obtain ⟨hy, hc, hz⟩ := h.rotate
  have h₁ : r^2*x = x*y*r^2 := by rw [sq, mul_assoc, h.first, ← mul_assoc, h.second, mul_assoc]
  have h₂ : r^2*y = x*r^2 := by rw [sq, mul_assoc, h.second, ← mul_assoc r (x*y), hz, mul_assoc]
  have h₃ : r^2*(x*y) = y*r^2 := by rw [sq, mul_assoc, hz, ← mul_assoc, h.first, mul_assoc]
  have hxy : x*(x*y) = y := by rw [← mul_assoc, h.square, one_mul]
  have hzy : x*y*y = x := by rw [mul_assoc, hy, mul_one]
  have hzx : x*y*x = y := by rw [mul_assoc, hc, hxy]
  have hyz : y*(x*y) = x := by rw [← mul_assoc, hc, hzy]
  have conj' (a b c d : G) (he : a*b = c*a) (hm : d*c = b) : IsConj a (d*a) := by
    refine ⟨toUnits b, ?_⟩
    change b*a = d*a*b
    rw [mul_assoc, he, ← mul_assoc, hm]
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨by rw [one_mul], by rw [one_mul]⟩
  · exact ⟨conj' _ _ _ _ h.second hxy, conj' _ _ _ _ h₃ rfl⟩
  · exact ⟨conj' _ _ _ _ hz hc, conj' _ _ _ _ h₁ hyz⟩
  · exact ⟨conj' _ _ _ _ h.first hzy, conj' _ _ _ _ h₂ hzx⟩

omit h in
private def joinEquiv (V C : Subgroup G) (hd : Disjoint V C)
    (hn : C ≤ normalizer V) : V × C ≃ ↥(V ⊔ C) :=
  Equiv.ofBijective (fun p => ⟨p.1.val * p.2.val, Subgroup.mul_mem _
    (le_sup_left (a := V) (b := C) p.1.property)
    (le_sup_right (a := V) (b := C) p.2.property)⟩) (by
      constructor
      · rintro ⟨a, b⟩ ⟨c, d⟩ he
        replace he : a.val * b.val = c.val * d.val := congrArg Subtype.val he
        have h₁ : c.val⁻¹ * a.val = d.val * b.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
        have hv : c.val⁻¹ * a.val ∈ V ⊓ C := ⟨V.mul_mem (V.inv_mem c.property) a.property,
          h₁.symm ▸ C.mul_mem d.property (C.inv_mem b.property)⟩
        have he' : c.val⁻¹ * a.val = 1 := by rw [disjoint_iff.mp hd] at hv; exact hv
        obtain rfl : c = a := Subtype.ext (inv_mul_eq_one.mp he')
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
      · rintro ⟨z, hz⟩
        change z ∈ (↑(V ⊔ C) : Set G) at hz
        rw [coe_mul_of_right_le_normalizer_left V C hn] at hz
        obtain ⟨v, hv, c, hc, he⟩ := hz
        exact ⟨(⟨v, hv⟩, ⟨c, hc⟩), Subtype.ext he⟩)

omit h in
theorem cyclic_sum {R : Type*} [AddCommMonoid R] [Fintype G] {a : G} {n : ℕ} (ha : orderOf a = n) (f : G → R) :
    ∑ c : zpowers a, f c = ∑ i : Fin n, f (a ^ (i : ℕ)) := by
  subst n
  exact (Equiv.sum_comp (finEquivZPowers (isOfFinOrder_of_finite a)) (fun c => f c.val)).symm

theorem klein_kernel [Finite G] :
    ∃ V : Subgroup G, zpowers x ⊔ zpowers y = V ∧
      (∀ a, a ∈ V ↔ a = 1 ∨ a = x ∨ a = y ∨ a = x*y) ∧ Nat.card V = 4 ∧
      zpowers r ≤ normalizer V ∧
      ∀ g : G, transporters g 1 + 3 * transporters g x = 4 * fixed g V := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  have hz : IsConj x (x*y) := hy.trans ⟨toUnits r, h.second⟩
  obtain ⟨V, hv, hv4, hvsum⟩ := four_group h.nontrivial h.square hy hz
  have hV : zpowers x ⊔ zpowers y = V := by
    refine le_antisymm (sup_le (zpowers_le.mpr ((hv _).mpr (by simp)))
      (zpowers_le.mpr ((hv _).mpr (by simp)))) ?_
    have hx : x ∈ zpowers x ⊔ zpowers y := zpowers_le.mp le_sup_left
    have hy' : y ∈ zpowers x ⊔ zpowers y := zpowers_le.mp le_sup_right
    intro a ha
    rcases (hv a).mp ha with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hx
    · exact hy'
    · exact mul_mem hx hy'
  have hn : zpowers r ≤ normalizer V := by
    rw [zpowers_le, mem_normalizer_iff]
    intro a
    rw [hv, hv, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
      mul_inv_eq_iff_eq_mul, one_mul, ← h.first, ← h.second, ← h.rotate.2.2]
    simp only [mul_right_inj, mul_eq_left]
    tauto
  exact ⟨V,hV,hv,hv4,hn,hvsum⟩

theorem class_sum [Fintype G] : Nat.card (tetra x y r) = 12 ∧ ∀ g : G,
    12 * fixed g (tetra x y r) = transporters g 1 + 3 * transporters g y +
      4 * (transporters g r + transporters g (r^2)) := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  obtain ⟨V,hV,hv,hv4,hn,hvsum⟩ := h.klein_kernel
  have hc : Nat.card (zpowers r) = 3 := (Nat.card_zpowers _).trans h.order
  have hd : Disjoint V (zpowers r) :=
    disjoint_of_coprime_natCard (by rw [hv4, hc]; decide)
  let e := joinEquiv V (zpowers r) hd hn
  rw [tetra, hV]
  have h12 : Nat.card ↥(V ⊔ zpowers r) = 12 := by
    rw [← Nat.card_congr e, Nat.card_prod, hv4, hc]
  refine ⟨h12, fun g => ?_⟩
  have he := sum_transporters g (V ⊔ zpowers r)
  rw [h12, ← Equiv.sum_comp e, Fintype.sum_prod_type] at he
  change (∑ v : V, ∑ c : zpowers r, transporters g (v.val * c.val)) = _ at he
  have hs (v : V) : (∑ c : zpowers r, transporters g (v.val * c.val)) =
      transporters g v.val + (transporters g r + transporters g (r^2)) := by
    obtain ⟨h₁, h₂⟩ := h.conj v.val ((hv _).mp v.property)
    rw [cyclic_sum h.order (fun a => transporters g (v.val * a)), Fin.sum_univ_three]
    change transporters g (v.val * r^0) + transporters g (v.val * r^1) +
      transporters g (v.val * r^2) = _
    rw [pow_zero, mul_one, pow_one, ← transporters_conj g h₁, ← transporters_conj g h₂, add_assoc]
  simp_rw [hs] at he
  rw [sum_add_distrib, sum_transporters, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    hv4, smul_eq_mul, ← hvsum, transporters_conj g hy] at he
  exact he.symm

end Frame
end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Disjoint unions of pieces conjugate into a split torus

A partition of the nonidentity elements into k punctured subgroups
conjugate into the torus gives a positive character identity involving
just k copies of the permutation character on translation cosets.
-/

section

open Matrix Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F]

def affine (C : Subgroup PSL(2,F)) : Subgroup PSL(2,F) := C ⊔ U F

theorem affine_relation {C : Subgroup PSL(2,F)} (hc : C ≤ T F) (x : PSL(2,F)) :
    Nat.card C * fixed x C + fixed x (U F) =
      1 * fixed x ⊥ + Nat.card C * fixed x (affine C) := by
  exact (affine_pair hc).relation x

/-- Class sums over H can be computed by gluing k subgroups of the
split torus at the identity. Subgroups in this list can repeat. -/
def ToralPieces (H : Subgroup PSL(2,F)) (k : ℕ) : Prop :=
  ∃ C : Fin k → Subgroup PSL(2,F), (∀ i, C i ≤ T F) ∧
    ∀ x, Nat.card H * fixed x H + k * fixed x ⊥ =
      fixed x ⊥ + ∑ i, Nat.card (C i) * fixed x (C i)

variable {H : Subgroup PSL(2,F)} {k : ℕ}

theorem ToralPieces.positive (h : ToralPieces H k) :
    ∃ (A : Fin k → Subgroup PSL(2,F)) (a : Fin k → ℕ),
      ∀ x, Nat.card H * fixed x H + k * fixed x (U F) =
        fixed x ⊥ + ∑ i, a i * fixed x (A i) := by
  obtain ⟨C, hc, hp⟩ := h
  refine ⟨fun i => affine (C i), fun i => Nat.card (C i), fun x => ?_⟩
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => affine_relation (hc i) x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, one_mul] at he
  specialize hp x
  dsimp only
  omega

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## TetrahedralPieces
-/

section

/-! # The three subgroups of order two and four subgroups of order three -/


open Finset Subgroup Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F] {x y r : PSL(2,F)}

theorem Frame.toral (h : Frame x y r) (hy : y ∈ T F) {w : PSL(2,F)}
    (hw : w ∈ T F) (hr : IsConj r w) :
    ToralPieces (tetra x y r) 7 := by
  let e : (Fin 3 ⊕ Fin 4) ≃ Fin 7 := finSumFinEquiv
  let C : (Fin 3 ⊕ Fin 4) → Subgroup PSL(2,F) :=
    Sum.elim (fun _ => zpowers y) (fun _ => zpowers w)
  refine ⟨C ∘ e.symm, ?_, ?_⟩
  · intro i
    change C (e.symm i) ≤ T F
    rcases e.symm i with i | i
    · exact zpowers_le.mpr hy
    · exact zpowers_le.mpr hw
  intro g
  have hh : IsConj x y := ⟨toUnits r, h.first⟩
  have hy2 : orderOf y = 2 := orderOf_eq_prime (by rw [sq, h.rotate.1])
    (fun he => h.nontrivial (isConj_one_left.mp (he ▸ hh)))
  have hw3 : orderOf w = 3 := by
    apply orderOf_eq_prime
    · have he := hr.pow 3
      rwa [h.cube, isConj_one_right] at he
    · intro he
      have h1 := isConj_one_left.mp (he ▸ hr)
      have := h.order
      simp [h1] at this
  have h₂ := sum_transporters g (zpowers y)
  have h₃ := sum_transporters g (zpowers w)
  rw [cyclic_sum hy2 (transporters g), Fin.sum_univ_two] at h₂
  rw [cyclic_sum hw3 (transporters g), Fin.sum_univ_three] at h₃
  change transporters g (y^0) + transporters g (y^1) = _ at h₂
  change transporters g (w^0) + transporters g (w^1) + transporters g (w^2) = _ at h₃
  rw [pow_one, pow_zero] at h₂
  rw [pow_one, pow_zero, ← transporters_conj g hr, ← transporters_conj g (hr.pow 2)] at h₃
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, C, Sum.elim_inl, Sum.elim_inr,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h.class_sum.1, h.class_sum.2, ← h₂, ← h₃, transporters_one]
  ring

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Explicit split tetrahedra in PSL₂

For q congruent to one modulo twelve take i² = −1 and use the
projective images of the Weyl matrix J and diag(i,−i). A determinant
one rotation of trace −1 cycles the three involutions.
-/

section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

private def rotation (a b : F) (hd : 2*a*b = 1) : SL(2,F) :=
  ⟨!![a,b;-a,b], by simp only [det_fin_two_of]; linear_combination hd⟩

private theorem rotation_conj {a b : F} (hd : 2*a*b = 1) (ht : a+b = -1)
    {w : Fˣ} (hw : orderOf w = 3) : IsConj (upper w 0) (rotation a b hd) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hd
  have hw3 : w^3 = 1 := hw ▸ pow_orderOf_eq_one w
  have hw' : (w : F) ≠ ↑w⁻¹ := by
    intro he
    have hh : w^2 = 1 := by rw [sq]; exact Units.ext (by
      change (w : F) * w = 1
      rw [← Units.mul_inv w, ← he])
    have hn := orderOf_dvd_of_pow_eq_one hh
    rw [hw] at hn
    contradiction
  have hp (v : Fˣ) (hv : v^3 = 1) (hn : v ≠ 1) :
      a * ((v : F) - b) + b * (-a) = ((v : F) - b) * v := by
    have he : (v : F)^3 = 1 := congrArg Units.val hv
    have hz : (v : F) ≠ 1 := fun e => hn (Units.ext e)
    have h : (v : F)^2 + v + 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
      linear_combination he
    linear_combination (v : F) * ht - hd - h
  have hn : w ≠ 1 := by rintro rfl; simp at hw
  have h₁ := hp w hw3 hn
  have h₂ := hp w⁻¹ (by rw [inv_pow, hw3, inv_one]) (inv_ne_one.mpr hn)
  let d := a * (↑w⁻¹ - (w : F))
  have hd' : d ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hw'.symm)
  let g : SL(2,F) := ⟨!![((w : F)-b)*d⁻¹, ↑w⁻¹-b; -a*d⁻¹, -a], by
    simp only [det_fin_two_of]
    have h := mul_inv_cancel₀ hd'
    dsimp [d] at *
    linear_combination h⟩
  refine ⟨toUnits g, ?_⟩
  change g * upper w 0 = rotation a b hd * g
  apply Subtype.ext
  change g.val * (upper w 0).val = (rotation a b hd).val * g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, rotation, upper]
  · linear_combination -d⁻¹ * h₁
  · simp only [Units.val_inv_eq_inv_val] at h₂; linear_combination -h₂
  · ring
  · ring

private theorem axes {a b : F} (hd : 2*a*b = 1) {i : Fˣ} (hi : (i : F)^2 = -1)
    (hb : b = -(i : F)*a) :
    rotation a b hd * J F = upper i 0 * rotation a b hd ∧
    rotation a b hd * upper i 0 = J F * upper i 0 * rotation a b hd := by
  have he : (i : F)*b = a := by rw [hb, ← mul_assoc, mul_neg, ← sq, hi, neg_neg, one_mul]
  constructor
  · apply Subtype.ext
    change (rotation a b hd).val * (J F).val = (upper i 0).val * (rotation a b hd).val
    ext x y
    fin_cases x <;> fin_cases y <;> simp [J, form, rotation, upper, inv_i hi] <;> grind
  · apply Subtype.ext
    change (rotation a b hd).val * (upper i 0).val =
      (J F).val * (upper i 0).val * (rotation a b hd).val
    ext x y
    fin_cases x <;> fin_cases y <;> simp [J, form, rotation, upper, inv_i hi] <;> grind

variable [Fintype F]

theorem split_frame (hq : Fintype.card F % 12 = 1) :
    ∃ (i : Fˣ) (r : PSL(2,F)), (i : F)^2 = -1 ∧
      Frame (proj F (J F)) (diagHom F i) r ∧ ∃ w ∈ T F, IsConj r w := by
  obtain ⟨u, hu⟩ := FiniteField.isSquare_neg_one_iff (F := F) |>.mpr (by omega)
  have un : u ≠ 0 := by rintro rfl; simp at hu
  let i := Units.mk0 u un
  have hi : (i : F)^2 = -1 := by rw [sq]; exact hu.symm
  have h₂ : (2 : F) ≠ 0 := two_ne (by omega)
  let a := (-1-(i : F))/2
  let b := ((i : F)-1)/2
  have hd : 2*a*b = 1 := by dsimp [a, b]; field_simp; linear_combination -hi
  have ht : a+b = -1 := by dsimp [a, b]; field_simp; ring
  have hb : b = -(i : F) * a := by dsimp [a, b]; field_simp; linear_combination -hi
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 (by rw [Fintype.card_units]; omega)
  have hr := (proj F).map_isConj (rotation_conj hd ht hw)
  have hc : proj F (rotation a b hd) ^ 3 = 1 := by
    have h := hr.pow 3
    change IsConj (diagHom F w ^ 3) _ at h
    rw [← map_pow, ← hw, pow_orderOf_eq_one, map_one, isConj_one_right] at h
    simpa only [hw] using h
  obtain ⟨hx, hy⟩ := axes hd hi hb
  refine ⟨i, proj F (rotation a b hd), hi, ⟨proj_J_ne_one, proj_J_mul, hc, ?_, ?_⟩,
    diagHom F w, ?_, hr.symm⟩
  · simpa only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul] using congrArg (proj F) hx
  · simpa only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul] using congrArg (proj F) hy
  · rw [← diag_range]
    exact ⟨w, rfl⟩

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## TetrahedralGroup
-/

section

/-! # Construction of the tetrahedral stabilizer and its seven cyclic pieces -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F]

theorem tetrahedral_exists (hq : Fintype.card F % 12 = 1) : ∃ H : Subgroup PSL(2,F), Tetrahedral H := by
  obtain ⟨i, r, hi, h, hr⟩ := split_frame hq
  exact ⟨_, i, r, hi, h, hr, rfl⟩

namespace Tetrahedral

variable {H : Subgroup PSL(2,F)} (h : Tetrahedral H)

include h

theorem card : Nat.card H = 12 := by
  obtain ⟨i, r, _, he, _, rfl⟩ := h
  exact he.class_sum.1

theorem pieces : ToralPieces H 7 := by
  obtain ⟨i, r, _, he, ⟨w, hw, hr⟩, rfl⟩ := h
  exact he.toral (by rw [← diag_range]; exact ⟨i, rfl⟩) hw hr

end Tetrahedral
end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Small orbits for tetrahedral groups

No orbit of axes has size one or two. Otherwise the threefold rotations
fix it pointwise and so do the two perpendicular involutions they generate.
This forces the order of every overgroup with semisimple elements only.
-/

section

open Matrix MulAction Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem fixed_of_cube {G X : Type*} [Group G] [MulAction G X] [Finite X]
    {L : Subgroup G} {v : X} (ho : Nat.card (orbit L v) < 3)
    {g : G} (hg : g ∈ L) (hp : g ^ 3 = 1) : g • v = v := by
  by_contra hn
  have he : g • g • g • v = v := by
    rw [← mul_smul, ← mul_smul, mul_assoc, ← pow_three, hp, one_smul]
  have h₁ : g • g • v ≠ v := by
    intro h
    rw [h] at he
    exact hn he
  have h₂ : g • g • v ≠ g • v := fun h => hn (MulAction.injective g h)
  let f : Fin 3 → orbit L v :=
    ![⟨v, 1, one_smul L v⟩, ⟨g • v, ⟨g, hg⟩, rfl⟩,
      ⟨g • g • v, ⟨g*g, L.mul_mem hg hg⟩, mul_smul g g v⟩]
  have hf : Function.Injective f := by
    intro i j hh
    have hc := congrArg Subtype.val hh
    fin_cases i <;> fin_cases j <;>
      simp [f, hn, Ne.symm hn, h₁, h₁.symm, h₂, h₂.symm] at hc ⊢
  exact ho.not_ge (by simpa using Nat.card_le_card_of_injective f hf)

variable {F : Type} [Field F] [Fintype F] {H L : Subgroup PSL(2,F)}

theorem Tetrahedral.orbit_bound (h : Tetrahedral H) (hle : H ≤ L)
    (h₂ : (2 : F) ≠ 0) {d : F} (hd : ¬ IsSquare d) (v : Axis d) :
    3 ≤ Nat.card (orbit L v) := by
  obtain ⟨i, r, hi, hf, _, rfl⟩ := h
  rw [tetra, sup_le_iff, sup_le_iff, zpowers_le, zpowers_le, zpowers_le] at hle
  obtain ⟨⟨hx, hy⟩, hr⟩ := hle
  by_contra! ho
  have hr' := fixed_of_cube ho hr hf.cube
  have hv (g : PSL(2,F)) (hg : g ∈ L) (hc : IsConj r (g*r)) : g • v = v := by
    have he := IsConj.pow 3 hc
    rw [hf.cube, isConj_one_right] at he
    simpa only [mul_smul, hr'] using fixed_of_cube ho (L.mul_mem hg hr) he
  have hx' := hv _ hx (hf.conj _ (by simp)).1
  have hy' := hv _ hy (hf.conj _ (by simp)).1
  change proj F (Split.upper i 0) • v = v at hy'
  rw [Axis.fixed_iff] at hx' hy'
  have ha := congrArg (fun m : Mat₂ F => m 0 1) hx'
  have hc := congrArg (fun m : Mat₂ F => m 0 1) hy'
  simp [J, form, Split.upper, Matrix.mul_apply, Fin.sum_univ_two, inv_i hi] at ha hc
  have ht := v.trace_zero
  rw [trace_fin_two] at ht
  have e₁ : v.val 0 0 = 0 := by
    apply (mul_eq_zero.mp (show 2 * v.val 0 0 = 0 by linear_combination ht - ha)).resolve_left h₂
  have e₂ : v.val 0 1 = 0 := by
    apply (mul_eq_zero.mp (show 2 * (i : F) * v.val 0 1 = 0 by linear_combination hc)).resolve_left
      (mul_ne_zero h₂ i.ne_zero)
  exact Axis.det_ne hd v (by simp [det_fin_two, e₁, e₂])

theorem Tetrahedral.orders (h : Tetrahedral H) (hle : H ≤ L)
    (hq : Fintype.card F % 2 = 1)
    (hg : ∀ g : SL(2,F), proj F g ∈ L → proj F g ≠ 1 → (direction g).det ≠ 0) :
    Nat.card L = 12 ∨ Nat.card L = 24 ∨ Nat.card L = 60 := by
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := F)
    (by intro he; rw [FiniteField.even_card_of_char_two he] at hq; omega)
  refine two_fixed_orders L (Axis d) ?_ ?_ (h.orbit_bound hle (two_ne hq) hd)
  · have hh := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
    rw [h.card] at hh
    omega
  · intro a ha
    obtain ⟨g, hg'⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2,F)) a.val
    change proj F g = a.val at hg'
    have hne : a.val ≠ 1 := fun he => ha (Subtype.ext he)
    change Nat.card {x : Axis d // a.val • x = x} = 2
    rw [← hg']
    exact Axis.fixed_pair (two_ne hq) hd (hg g (hg'.symm ▸ a.property) (hg' ▸ hne))

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## TetrahedralGeneration
-/

section

/-! # Overgroups of the tetrahedral stabilizer with unipotent elements -/


open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

section

variable {K : Subgroup SL(2,F)}

theorem all_translations [Fintype F] (hp : (Fintype.card F).Prime)
    {b : F} (hb : b ≠ 0) (ht : upper 1 b ∈ K) : ∀ t : F, upper 1 t ∈ K := by
  let V := translations F ⊓ K
  have hd : Nat.card V ∣ Fintype.card F := by
    rw [← card_translations]
    exact card_dvd_of_le inf_le_left
  have he : V = translations F := by
    apply Subgroup.eq_of_le_of_card_ge inf_le_left
    rw [card_translations]
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · have h : V = ⊥ := Subgroup.eq_bot_of_card_eq V hh
      have hm : upper 1 b ∈ V := ⟨⟨b, rfl⟩, ht⟩
      rw [h, mem_bot, ← upper_one] at hm
      exact False.elim (hb (upper_inj hm).2)
    · exact hh.ge
  intro t
  have hh : upper 1 t ∈ V := by rw [he]; exact ⟨t, rfl⟩
  exact hh.2

end

private theorem fixed_infinity {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2 : F) ≠ 0)
    (Q : SL(2,F)) :
    (Q⁻¹ * J F * Q) 1 0 ≠ 0 ∨ (Q⁻¹ * upper i 0 * Q) 1 0 ≠ 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := upper_of_zero h.1
  obtain ⟨w, hw⟩ := upper_of_zero h.2
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hu hw
  have a := congrArg (fun m : SL(2,F) => m.val 0 0) hu
  have b := congrArg (fun m : SL(2,F) => m.val 1 0) hu
  have c := congrArg (fun m : SL(2,F) => m.val 0 0) hw
  have d := congrArg (fun m : SL(2,F) => m.val 1 0) hw
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  simp [J, form, upper, inv_i hi] at a b c d
  have hn : Q 0 0 ≠ 0 := by
    intro hz
    have he := det_entries Q
    simp [a, hz] at he
  have h₁ : Q 1 0 ≠ 0 := by rw [a]; exact mul_ne_zero hn u.ne_zero
  have e₁ : (i : F) = w := by apply mul_right_cancel₀ hn; rw [c, mul_comm]
  have e₂ : -(i : F) = w := by apply mul_right_cancel₀ h₁; rw [neg_mul, d, mul_comm]
  apply mul_ne_zero h₂ i.ne_zero
  linear_combination e₁ - e₂

variable [Fintype F] {H L : Subgroup PSL(2,F)}

theorem Tetrahedral.full_of_unipotent (h : Tetrahedral H) (hle : H ≤ L)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 2 = 1)
    {g : SL(2,F)} (hg : proj F g ∈ L) (hne : proj F g ≠ 1) (hz : (direction g).det = 0) :
    L = ⊤ := by
  rw [direction_det, sub_eq_zero] at hz
  obtain ⟨g, ht, hg, hne⟩ : ∃ a : SL(2,F), a.val.trace = 2 ∧ proj F a ∈ L ∧ proj F a ≠ 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq g.val.trace 2 (by rw [← hz]; ring) with e | e
    · exact ⟨g, e, hg, hne⟩
    · exact ⟨-g, by simp [e], by rwa [proj_neg], by rwa [proj_neg]⟩
  obtain ⟨Q, b, he⟩ := conjugate_translation ht
  let f := (proj F).comp (MulAut.conj Q).toMonoidHom
  let K := L.comap f
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, upper_one, mul_one, mul_inv_cancel] at he
    exact hne (by rw [← he, map_one])
  have hm : upper 1 b ∈ K := by
    change proj F (Q * upper 1 b * Q⁻¹) ∈ L
    rwa [he]
  have hv := all_translations hp hb hm
  obtain ⟨i, r, hi, _, _, rfl⟩ := h
  rw [tetra, sup_le_iff, sup_le_iff, zpowers_le, zpowers_le, zpowers_le] at hle
  have hin (x : SL(2,F)) (hx : proj F x ∈ L) : Q⁻¹ * x * Q ∈ K := by
    change proj F (Q * (Q⁻¹ * x * Q) * Q⁻¹) ∈ L
    simpa [mul_assoc] using hx
  have htop : K = ⊤ := by
    rcases fixed_infinity hi (two_ne hq) Q with e | e
    · exact generated_by_translations hv (hin _ hle.1.1) e
    · exact generated_by_translations hv (hin _ hle.1.2) e
  have hs : Function.Surjective (proj F) := QuotientGroup.mk'_surjective _
  apply Subgroup.comap_injective (show Function.Surjective f from hs.comp (MulAut.conj Q).surjective)
  rw [Subgroup.comap_top]
  exact htop

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Maximal tetrahedral stabilizers

When q is prime and 13 modulo 24, and q² is −1 modulo 5, Lagrange's
theorem rules out overgroups of orders 24 and 60. The two fixed point
count and the generation argument therefore prove maximality.
-/

section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] {H : Subgroup PSL(2,F)}

theorem card_PSL (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card PSL(2,F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  have he := proj_card_double (minus_one_ne hq) ⊤ (Subgroup.mem_top _)
  rw [map_top_of_surjective (proj F) (QuotientGroup.mk'_surjective _), card_top, card_top] at he
  rw [he]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Fˣ))
  rw [card_SL_mul_card_units, card_GL_field, Fin.prod_univ_two, Nat.card_units,
    Nat.card_eq_fintype_card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F from Fintype.card_pos)
  rw [hk, show (1+k)^2 - 1 = k * (k+2) by
        rw [show (1+k)^2 = k * (k+2)+1 by ring, Nat.add_sub_cancel],
      show (1+k)^2 - (1+k) = k * (1+k) by
        rw [show (1+k)^2 = k * (1+k)+(1+k) by ring, Nat.add_sub_cancel],
      Nat.add_sub_cancel_left]
  ring

theorem overgroup_orders (h : Tetrahedral H)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 2 = 1)
    {L : Subgroup PSL(2,F)} (hle : H ≤ L) (hne : L ≠ ⊤) :
    Nat.card L = 12 ∨ Nat.card L = 24 ∨ Nat.card L = 60 :=
  h.orders hle hq fun _ hg hn hz => hne (h.full_of_unipotent hle hp hq hg hn hz)

private theorem residues {q : ℕ} (hq : q % 24 = 13) (h₅ : q % 5 = 2 ∨ q % 5 = 3) :
    ¬ 16 ∣ q * (q-1) * (q+1) ∧ ¬ 5 ∣ q * (q-1) * (q+1) := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod q]
    rcases (show q % 16 = 5 ∨ q % 16 = 13 by omega) with he | he
    · rw [he, show (q-1) % 16 = 4 by omega, show (q+1) % 16 = 6 by omega]
      decide
    · rw [he, show (q-1) % 16 = 12 by omega, show (q+1) % 16 = 14 by omega]
      decide
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod q]
    rcases h₅ with he | he
    · rw [he, show (q-1) % 5 = 1 by omega, show (q+1) % 5 = 3 by omega]
      decide
    · rw [he, show (q-1) % 5 = 2 by omega, show (q+1) % 5 = 4 by omega]
      decide

theorem not_top_of_order {n : ℕ} (hc : Nat.card H = n) (hn : n ≤ 60)
    (hq : Fintype.card F % 2 = 1) (hl : 13 ≤ Fintype.card F) : H ≠ ⊤ := by
  intro he
  rw [he, card_top] at hc
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hl (show 12 ≤ Fintype.card F - 1 by omega))
    (show 14 ≤ Fintype.card F + 1 by omega)
  rw [← card_PSL hq, hc] at hh
  omega

theorem not_normal_of_order {n : ℕ} (hc : Nat.card H = n) (hn : n ≤ 60) (hn' : 1 < n)
    (hq : Fintype.card F % 2 = 1) (hl : 13 ≤ Fintype.card F) : ¬ H.Normal := by
  have := ProjectiveSpecialLinearGroup.rank_two_simple (F := F)
    (by rw [Nat.card_eq_fintype_card]; omega)
  intro h
  rcases Normal.eq_bot_or_eq_top H with he | he
  · rw [he, card_bot] at hc
    omega
  · exact not_top_of_order hc hn hq hl he

theorem Tetrahedral.maximal (h : Tetrahedral H) (hp : (Fintype.card F).Prime)
    (hq : Fintype.card F % 24 = 13) (h₅ : Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3) :
    IsCoatom H := by
  have ho : Fintype.card F % 2 = 1 := by omega
  refine ⟨not_top_of_order h.card (by decide) ho (by omega), ?_⟩
  intro L hlt
  by_contra hn
  have hd := Nat.mul_dvd_mul_left 2 (card_subgroup_dvd_card L)
  rw [card_PSL ho] at hd
  rcases overgroup_orders h hp ho hlt.le hn with hh | hh | hh
  · exact hlt.ne (eq_of_le_of_card_ge hlt.le (by rw [hh, h.card]))
  · rw [hh] at hd
    exact (residues hq h₅).1 (dvd_trans (by decide) hd)
  · rw [hh] at hd
    exact (residues hq h₅).2 (dvd_trans (by decide) hd)

theorem Tetrahedral.primitive (h : Tetrahedral H) (hp : (Fintype.card F).Prime)
    (hq : Fintype.card F % 24 = 13) (h₅ : Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3)
    {M : Type} [Field M] [NumberField M] (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    subfield ρ ⊤ ⋖ subfield ρ H ∧
    (letI := (IntermediateField.inclusion (base_le ρ H)).toAlgebra
     ¬ Normal (subfield ρ ⊤) (subfield ρ H)) :=
  ⟨primitive_of_maximal ρ hρ (h.maximal hp hq h₅),
    not_normal_of_action ρ hρ (not_normal_of_order h.card (by decide) (by decide)
      (by omega) (by omega))⟩

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Trace-zero conjugacy in dimension two

For a field of size congruent to three modulo four the polynomial
`X² + 1` is irreducible. A sum of two squares allows us to choose a
conjugating matrix of determinant exactly one.
-/

section

open Matrix
open scoped MatrixGroups

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F]

theorem nonsquare (hq : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) :=
  fun h => FiniteField.isSquare_neg_one_iff.mp h hq

theorem signs_ne (hq : Fintype.card F % 4 = 3) : (-1 : F) ≠ 1 :=
  fun h => nonsquare hq ⟨1, by rw [mul_one, h]⟩

theorem squares (hq : Fintype.card F % 4 = 3) (z : F) : ∃ x y : F, x^2 + y^2 = z := by
  classical
  by_cases hz : IsSquare z
  · obtain ⟨x, rfl⟩ := hz
    exact ⟨x, 0, by simp [sq]⟩
  have hn : z ≠ 0 := by rintro rfl; exact hz ⟨0, by simp⟩
  have he : IsSquare (-z) := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hn)).mp
    rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr (nonsquare hq),
      quadraticChar_neg_one_iff_not_isSquare.mpr hz]
    norm_num
  obtain ⟨w, hw⟩ := he
  have : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  obtain ⟨a, b, hab⟩ := CharP.sq_add_sq F (ringChar F) (-1)
  push_cast at hab
  refine ⟨(a : F) * w, (b : F) * w, ?_⟩
  rw [mul_pow, mul_pow, ← add_mul, hab, neg_one_mul, sq, ← hw, neg_neg]

theorem form_conj (hq : Fintype.card F % 4 = 3)
    {a b c : F} (h : a^2 + b*c = -1) : IsConj (J F) (form a b c h) := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [mul_zero, add_zero, sq] at h
    exact nonsquare hq ⟨a, h.symm⟩
  obtain ⟨x, y, he⟩ := squares hq (-c)⁻¹
  let g : SL(2, F) := ⟨!![x + a*y, y - a*x; c*y, -c*x], by
    simp only [det_fin_two_of]
    linear_combination -c * he + mul_inv_cancel₀ (neg_ne_zero.mpr hc)⟩
  refine ⟨toUnits g, ?_⟩
  change g * J F = form a b c h * g
  apply Subtype.ext
  change g.val * (J F).val = (form a b c h).val * g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, J, form]
  · linear_combination -y * h
  · linear_combination x * h
  · ring
  · ring

theorem klein (hq : Fintype.card F % 4 = 3) :
    ∃ V : Subgroup PSL(2, F), ∀ g : PSL(2, F),
      transporters g 1 + 3 * transporters g (proj F (J F)) = 4 * fixed g V := by
  obtain ⟨a, b, hab⟩ := squares hq (-1)
  have he : a^2 + b*b = -1 := by rwa [← sq]
  have hw : b^2 + (-a)*(-a) = -1 := by rw [neg_mul_neg, ← sq, add_comm, hab]
  have hh : J F * form a b b he = form b (-a) (-a) hw := by
    apply Subtype.ext
    change (J F).val * (form a b b he).val = (form b (-a) (-a) hw).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, form]
  obtain ⟨V, _, _, hV⟩ := four_group proj_J_ne_one proj_J_mul
    ((proj F).map_isConj (form_conj hq he)) (by
      rw [← map_mul, hh]
      exact (proj F).map_isConj (form_conj hq hw))
  exact ⟨V, hV⟩

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Four possible off-diagonal products in a proper overgroup

Left and right diagonal multiplication preserve the product of the
off-diagonal entries. The Weyl element acts on that statistic by
x ↦ −1 − x. In a proper overgroup it suffices to compare one matrix
outside the normalizer to each of its translates.
-/

section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

section

variable {H : Subgroup SL(2,F)} (hD : dihedral F ≤ H)
include hD

variable [Fintype F] (hq : Fintype.card F % 4 = 3)
include hq

private theorem full_of_translation {b : F} (hb : b ≠ 0) (ht : upper 1 b ∈ H) : H = ⊤ := by
  have hs (x : F) : upper 1 (x^2 * b) ∈ H := by
    by_cases hx : x = 0
    · simp [hx, upper_one]
    let a := Units.mk0 x hx
    have hh := H.mul_mem (H.mul_mem (diag_mem hD a) ht) (diag_mem hD a⁻¹)
    rw [upper_mul, upper_mul, mul_one, mul_inv_cancel, inv_inv,
      zero_mul, add_zero, mul_zero, zero_add] at hh
    convert hh using 2
    change x^2 * b = x * b * x
    ring
  apply full_of_translations hD
  intro r
  obtain ⟨x, y, he⟩ := squares hq (r / b)
  have hh := H.mul_mem (hs x) (hs y)
  rw [upper_mul, one_mul, inv_one, Units.val_one, one_mul, mul_one, add_comm, ← add_mul, he,
    div_mul_cancel₀ _ hb] at hh
  exact hh

/-- A proper overgroup has only diagonal upper triangular elements. -/
theorem upper_diagonal (hne : H ≠ ⊤) {g : SL(2,F)} (hg : g ∈ H) (hc : g 1 0 = 0) :
    g 0 1 = 0 := by
  obtain ⟨a, he⟩ := upper_of_zero hc
  by_contra hb
  have hh := H.mul_mem (show upper a (g 0 1) ∈ H by rwa [← he]) (diag_mem hD a⁻¹)
  rw [upper_mul, mul_inv_cancel, inv_inv, mul_zero, zero_add] at hh
  exact hne (full_of_translation hD hq (mul_ne_zero hb a.ne_zero) hh)

end

def off (g : SL(2,F)) : F := g 0 1 * g 1 0

private lemma off_left (u : Fˣ) (g : SL(2,F)) : off (upper u 0 * g) = off g := by
  change ((upper u 0).val * g.val) 0 1 * ((upper u 0).val * g.val) 1 0 = _
  simp [off, upper, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

private lemma off_right (u : Fˣ) (g : SL(2,F)) : off (g * upper u 0) = off g := by
  change (g.val * (upper u 0).val) 0 1 * (g.val * (upper u 0).val) 1 0 = _
  simp [off, upper, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

private lemma off_flip (g : SL(2,F)) : off (J F * g) = -1 - off g := by
  change ((J F).val * g.val) 0 1 * ((J F).val * g.val) 1 0 = _
  simp [off, J, form, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(det_entries g)

variable [Fintype F] {H : Subgroup SL(2,F)} (hD : dihedral F ≤ H)
  (hq : Fintype.card F % 4 = 3) (hne : H ≠ ⊤)

include hD hq hne

private lemma zero_diagonal {g : SL(2,F)} (hg : g ∈ H) (hc : g 1 0 = 0) :
    ∃ a : Fˣ, g = upper a 0 := by
  obtain ⟨a, he⟩ := upper_of_zero hc
  rw [upper_diagonal hD hq hne hg hc] at he
  exact ⟨a, he⟩

private lemma first_column {g : SL(2,F)} (hg : g ∈ H) (ho : g ∉ dihedral F) :
    g 0 0 ≠ 0 ∧ g 1 0 ≠ 0 := by
  constructor
  · intro ha
    have hc : (J F * g) 1 0 = 0 := by
      change ((J F).val * g.val) 1 0 = 0
      simp [J, form, Matrix.mul_apply, Fin.sum_univ_two, ha]
    obtain ⟨a, he⟩ := zero_diagonal hD hq hne (H.mul_mem (hD J_mem) hg) hc
    exact ho (((dihedral F).mul_mem_cancel_left J_mem).mp (.inl ⟨a, he.symm⟩))
  · intro hc
    obtain ⟨a, he⟩ := zero_diagonal hD hq hne hg hc
    exact ho (.inl ⟨a, he.symm⟩)

theorem nonzero_entries {g : SL(2,F)} (hg : g ∈ H) (ho : g ∉ dihedral F) :
    g 0 0 ≠ 0 ∧ off g ≠ 0 := by
  obtain ⟨ha, hc⟩ := first_column hD hq hne hg ho
  have hb := (first_column hD hq hne (H.mul_mem hg (hD J_mem))
    (mt ((dihedral F).mul_mem_cancel_right J_mem).mp ho)).1
  change (g.val * (J F).val) 0 0 ≠ 0 at hb
  simp [J, form, Matrix.mul_apply, Fin.sum_univ_two] at hb
  exact ⟨ha, mul_ne_zero hb hc⟩

private lemma proportional_double {g w : SL(2,F)} (hg : g ∈ H) (hw : w ∈ H)
    (he : g 0 0 * w 1 0 = g 1 0 * w 0 0) : off w = off g := by
  have hc : (g⁻¹ * w) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    change (!![g 1 1, -g 0 1; -g 1 0, g 0 0] * w.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, he]
  obtain ⟨a, ha⟩ := zero_diagonal hD hq hne (H.mul_mem (H.inv_mem hg) hw) hc
  rw [inv_mul_eq_iff_eq_mul] at ha
  rw [ha, off_right]

private lemma square_match {g w : SL(2,F)} (hg : g ∈ H) (hw : w ∈ H)
    (ho : g ∉ dihedral F) (hp : w ∉ dihedral F)
    (hs : IsSquare (g 0 0 * g 1 0 / (w 0 0 * w 1 0))) : off w = off g := by
  obtain ⟨ha, hc⟩ := first_column hD hq hne hg ho
  obtain ⟨hb, hd⟩ := first_column hD hq hne hw hp
  obtain ⟨r, hr⟩ := hs
  have hn : r ≠ 0 := by
    intro he
    have hh := div_ne_zero (mul_ne_zero ha hc) (mul_ne_zero hb hd)
    exact hh (by rw [hr, he, mul_zero])
  have he := (div_eq_iff (mul_ne_zero hb hd)).mp hr
  let u := Units.mk0 (r * w 1 0 / g 1 0) (div_ne_zero (mul_ne_zero hn hd) hc)
  rw [← off_left u w]
  apply proportional_double hD hq hne hg (H.mul_mem (diag_mem hD u) hw)
  change g 0 0 * ((upper u 0).val * w.val) 1 0 = g 1 0 * ((upper u 0).val * w.val) 0 0
  simp [upper, Matrix.mul_apply, Fin.sum_univ_two, u]
  field_simp
  linear_combination he

theorem four_values {g w : SL(2,F)} (hg : g ∈ H) (ho : g ∉ dihedral F) (hw : w ∈ H) :
    off w ∈ ({0, -1, off g, -1 - off g} : Finset F) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hp : w ∈ dihedral F
  · rcases hp with (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact .inl (by simp [off, upper])
    · exact .inr (.inl (by simp [off, anti]))
  right; right
  let z := g 0 0 * g 1 0 / (w 0 0 * w 1 0)
  by_cases hz : IsSquare z
  · exact .inl (square_match hD hq hne hg hw ho hp hz)
  have he : IsSquare (-z) := by
    have hn : z ≠ 0 := by rintro h; exact hz ⟨0, by rw [h, mul_zero]⟩
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hn)).mp
    rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr (nonsquare hq),
      quadraticChar_neg_one_iff_not_isSquare.mpr hz]
    norm_num
  have hv : (J F * w) 0 0 * (J F * w) 1 0 = -(w 0 0 * w 1 0) := by
    change ((J F).val * w.val) 0 0 * ((J F).val * w.val) 1 0 = _
    simp [J, form, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hh := square_match hD hq hne hg (H.mul_mem (hD J_mem) hw) ho
    (mt ((dihedral F).mul_mem_cancel_left J_mem).mp hp) (by rwa [hv, div_neg])
  rw [off_flip] at hh
  right
  rw [← hh]
  ring

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## ProjectiveDihedral
-/

section

/-! # The projective Borel and the normalizer of the split torus -/


open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

variable (F) in
def B := (borel F).map (proj F)

variable [Fintype F]

theorem card_B (hq : Fintype.card F % 4 = 3) :
    2 * Nat.card (B F) = Fintype.card Fˣ * Fintype.card F :=
  (proj_card_double (signs_ne hq) (borel F) ⟨-1, 0, upper_neg_one⟩).trans (card_borel F)

theorem card_D (hq : Fintype.card F % 4 = 3) : Nat.card (D F) = Fintype.card Fˣ := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact (proj_card_double (signs_ne hq) (dihedral F) (.inl ⟨-1, upper_neg_one⟩)).trans (card_dihedral F)

end TruthMines.ZetaMultiplicity.Odd

end
