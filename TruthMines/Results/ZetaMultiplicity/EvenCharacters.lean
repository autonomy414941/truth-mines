module

public import TruthMines.Results.ZetaMultiplicity.Heilbronn
import all TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.LinearCore
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Representation Theory of SL₂(2^f) and Small Stabilizers

Centralizer trace coordinates, square map, translation degree, Borel parity, Gelfand model, irreducible degree bounds, involution models, and small-stabilizer density.
-/

@[expose] public noncomputable section
/-!
## Trace coordinates on centralizers in even characteristic

For commuting matrices x and y the cross product of their two trace
coordinates, taken against 1 and g, is tr(x⁻¹y) tr(g). This gives a
projective coordinate on every centralizer of an element of odd
order greater than one. A coset missing all involutions omits one
of the projective coordinates.
-/

section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [CharP F 2]

abbrev tr (x : SL(2,F)) : F := x.val.trace

theorem tr_zero (x : SL(2,F)) : tr x = 0 ↔ x*x = 1 := by
  rw [tr, trace_fin_two, involution_iff, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

omit [CharP F 2] in
theorem tr_sum (x : SL(2,F)) : tr x • (1 : Matrix (Fin 2) (Fin 2) F) = x.val + (x⁻¹).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr, trace_fin_two, SpecialLinearGroup.coe_inv, adjugate_fin_two, add_comm]

theorem tr_comm {x y : SL(2,F)} (hc : Commute x y) :
    tr y • x.val + tr x • y.val = tr (x⁻¹*y) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  calc
    _ = x.val * (tr y • (1 : Matrix (Fin 2) (Fin 2) F)) +
        (tr x • (1 : Matrix (Fin 2) (Fin 2) F)) * y.val := by simp
    _ = _ := by
      simp only [tr_sum, Matrix.mul_add, Matrix.add_mul, ← SpecialLinearGroup.coe_mul,
        _root_.mul_inv_rev, inv_inv, hc.inv_right.eq]
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add, add_comm]

theorem tr_cross {x y : SL(2,F)} (hc : Commute x y) (g : SL(2,F)) :
    tr y * tr (g*x) + tr x * tr (g*y) = tr (x⁻¹*y) * tr g := by
  have hh := congrArg (fun z => Matrix.trace (g.val * z)) (tr_comm hc)
  simpa only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Matrix.mul_one, tr, SpecialLinearGroup.coe_mul] using hh

theorem comm_trans {x y z : SL(2,F)} (hx : tr x ≠ 0) (hy : Commute x y) (hz : Commute x z) :
    Commute y z := by
  have he := tr_comm hy
  have hu := congrArg (fun m => m * z.val) he
  have hl := congrArg (fun m => z.val * m) he
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hu
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hl
  have hh := hu.trans hl.symm
  rw [← SpecialLinearGroup.coe_mul, hz.eq, SpecialLinearGroup.coe_mul] at hh
  exact Subtype.ext (smul_right_injective _ hx (add_left_cancel hh))

variable [Fintype F]

theorem tr_ne_of_comm {x y : SL(2,F)} (hx : tr x ≠ 0) (hy : Commute x y) (hn : y ≠ 1) :
    tr y ≠ 0 := fun h => hx ((tr_zero x).mpr
      (central_involution ((tr_zero y).mp h) hn hy))

omit [Fintype F] [CharP F 2] in
theorem det_add_scalar (m : Matrix (Fin 2) (Fin 2) F) (u : F) :
    (m + u • (1 : Matrix (Fin 2) (Fin 2) F)).det = m.det + u*(u+m.trace) := by
  simp [det_fin_two, trace_fin_two]
  ring

omit [Fintype F] in
theorem tr_eq_of_comm {x y : SL(2,F)} (hx : tr x ≠ 0) (hc : Commute x y) (h : tr y = tr x) :
    y = x ∨ y = x⁻¹ := by
  let u := tr (x⁻¹*y) / tr x
  have he := tr_comm hc
  rw [h, ← smul_add] at he
  have hh : y.val = x.val + u • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have hu : x.val + y.val = u • (1 : Matrix (Fin 2) (Fin 2) F) := by
      apply smul_right_injective _ hx
      dsimp only
      rw [he, smul_smul, show tr x * u = _ from mul_div_cancel₀ _ hx]
    rw [← hu, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hd := y.prop
  change y.val.det = 1 at hd
  rw [hh, det_add_scalar, x.prop, add_eq_left] at hd
  rcases mul_eq_zero.mp hd with hu|hu
  · left
    exact Subtype.ext (by rw [hh,hu,zero_smul,add_zero])
  · right
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hu
    change u = tr x at hu
    exact Subtype.ext (by rw [hh,hu,tr_sum,← add_assoc,CharTwo.add_self_eq_zero,zero_add])

end TruthMines.ZetaMultiplicity.Split

end

/-!
## CentralSize
-/

section

/-! # Parity and centralizers in characteristic two -/


open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {K : Subgroup SL(2,F)} {x : SL(2,F)}

theorem even_size (F : Type) [Field F] [Fintype F] [CharP F 2] :
    2 ∣ Fintype.card F :=
  (CharP.cast_eq_zero_iff F 2 _).mp (Nat.cast_card_eq_zero F)

theorem odd_size (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0) : ¬2 ∣ Nat.card K := by
  rw [Nat.card_eq_fintype_card]
  intro h
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card (G := K) 2 h
  have hn : y.val ≠ 1 := fun e => by
    have : y = (1:K) := Subtype.ext e
    simp [this] at hy
  exact ho y y.prop hn ((tr_zero _).mpr (congrArg Subtype.val
    (show y*y = 1 by simpa only [hy,sq] using pow_orderOf_eq_one y)))

abbrev cent (x : SL(2,F)) := Subgroup.centralizer ({x} : Set SL(2,F))

omit [Fintype F] [CharP F 2] in
theorem mem_cent {y : SL(2,F)} : y ∈ cent x ↔ Commute x y :=
  Subgroup.mem_centralizer_singleton_iff.trans eq_comm

omit [Fintype F] [CharP F 2] in
theorem tr_conj (g x : SL(2,F)) : tr (MulAut.conj g x) = tr x := by
  rw [MulAut.conj_apply, tr, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
    Matrix.one_mul]

end TruthMines.ZetaMultiplicity.Split

end

/-!
## FrobeniusConstituent
-/

section

/-! # Divisibility of constituent multiplicities for a Frobenius pair -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity.FrobeniusPair

variable {G : Type} [Group G] [Finite G] {C U : Subgroup G}
variable [TopologicalSpace G] [DiscreteTopology G] (h : FrobeniusPair C U)

include h

theorem divides_mult (i : Irr ℂ G) :
    (Nat.card C : ℤ) ∣ ((cosetRep (⊥ : Subgroup G)).mult i : ℤ) - (cosetRep U).mult i := by
  have he := mult_identity C U ⊥ (C ⊔ U) (Nat.card C) 1 1 (Nat.card C)
    (fun x => by simpa only [one_mul] using h.relation x) i
  simp only [one_mul] at he
  refine ⟨((cosetRep C).mult i : ℤ) - (cosetRep (C ⊔ U)).mult i, ?_⟩
  zify at he
  rw [mul_sub]
  omega

end TruthMines.ZetaMultiplicity.FrobeniusPair

end

/-!
## InvolutionOrders
-/

section

/-! # Propagating equality of orders via involutions -/


namespace TruthMines.ZetaMultiplicity.Involutions

private theorem squeeze {m c d t : ℤ} (ht : 0 < t) (hd : d ≤ c) (hc : c ≤ m)
    (he : 2*t*d + m = t*c + (t+1)*m) : d = m := by
  apply le_antisymm (hd.trans hc)
  apply le_of_mul_le_mul_left _ ht
  have hh := mul_le_mul_of_nonneg_left hd ht.le
  linear_combination hh - he

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {U C : Subgroup G} (h : Involutions U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hρ

theorem propagate {s : ℂ} (ha : multiplicity (subfield ρ U) s = multiplicity (subfield ρ ⊥) s)
    (H : Subgroup G) : multiplicity (subfield ρ H) s = multiplicity (subfield ρ ⊥) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let : Fintype G := Fintype.ofFinite _
    apply order_rigidity ρ hρ s _ H
    intro g
    by_cases hg : g = 1
    · exact ⟨⊥, hg, rfl⟩
    obtain ⟨A, D, hgD, had, hcard, he⟩ := h.cover hg
    refine ⟨D, hgD, ?_⟩
    have hu : 0 < (↑(Nat.card U-1) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt h.nontrivial
    apply squeeze hu (quadratic_fixed ρ hρ had hcard s) (fixed_le_top ρ hρ A s)
    have ht := order_identity ρ hρ D ⊥ A U (2*(Nat.card U-1)) 1 (Nat.card U-1) (Nat.card U) he s
    have hq : (↑(Nat.card U-1) : ℤ) + 1 = Nat.card U := by have := h.nontrivial; omega
    rw [hq]
    simp only [multiplicity, ite_eq_left hs] at ha ⊢
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, ha] using ht
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity.Involutions

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    (ρ : G →* Gal(M/ℚ))

omit [Finite G] in
theorem subfield_bot_order : zetaOrder (subfield ρ ⊥) = zetaOrder M := by
  apply zetaOrder_congr
  rw [subfield, Subgroup.map_bot, IntermediateField.fixedField_bot]
  exact (IntermediateField.topEquiv : (⊤ : IntermediateField ℚ M) ≃ₐ[ℚ] M).toRingEquiv

omit [Finite G] in
theorem subfield_bot_multiplicity : multiplicity (subfield ρ ⊥) = multiplicity M := by
  unfold multiplicity
  rw [subfield_bot_order]

end TruthMines.ZetaMultiplicity

end

/-!
## InvolutionModel
-/

section

/-! # The relative order and the loss in a fixed field -/


namespace TruthMines.ZetaMultiplicity.Involutions

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {U C : Subgroup G} (h : Involutions U) (hc : FrobeniusPair C U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

def relative (ρ : G →* Gal(M/ℚ)) (U C : Subgroup G) (s : ℂ) : ℤ :=
  (multiplicity M s - multiplicity (subfield ρ U) s) / Nat.card C

include hc hρ

theorem relative_mul (s : ℂ) :
    (Nat.card C : ℤ)*relative ρ U C s = multiplicity M s - multiplicity (subfield ρ U) s := by
  apply Int.mul_ediv_cancel'
  rw [← subfield_bot_multiplicity ρ]
  exact hc.divides ρ hρ s

theorem relative_nonneg (s : ℂ) : 0 ≤ relative ρ U C s := by
  have he := fixed_le_top ρ hρ U s
  rw [subfield_bot_multiplicity] at he
  apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < Nat.card C by exact_mod_cast Nat.card_pos)
  rw [relative_mul hc ρ hρ]
  exact sub_nonneg.mpr he

theorem relative_mass : HasMass (relative ρ U C)
    (((Module.finrank ℚ M : ℝ) - Module.finrank ℚ M / (Nat.card U : ℝ)) / Nat.card C) := by
  have ht : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  apply HasMass.of_mul (k := Nat.card C) Nat.card_pos
  simp_rw [relative_mul hc ρ hρ, mul_div_cancel₀ _ ht.ne']
  exact (HasMass.zeta M).sub (HasMass.fixedField ρ hρ U)

include h

theorem relative_zero {s : ℂ} (he : relative ρ U C s = 0) (H : Subgroup G) :
    multiplicity (subfield ρ H) s = multiplicity M s := by
  have hh := relative_mul hc ρ hρ s
  rw [he, mul_zero, eq_comm, sub_eq_zero] at hh
  rw [← subfield_bot_multiplicity ρ] at hh ⊢
  exact h.propagate ρ hρ hh.symm H

theorem fixed_loss (H : Subgroup G) (n : ℕ) :
    1 - Nat.card H * ((n : ℝ) * ((1 - 1 / (Nat.card U : ℝ)) / Nat.card C) + 1 / Nat.card G)
      ≤ certifiedDensity (subfield ρ H) (n+1) := by
  have he := ((relative_mass hc ρ hρ).mul n).add (HasMass.fixedField ρ hρ ⊤)
  have hh := ((HasMass.fixedField ρ hρ H).sub he).certify (subfield ρ H) (k := 1)
    Nat.one_pos (n := n+1) (by
      intro z
      have ha := relative_nonneg hc ρ hρ z
      have hb := multiplicity_nonneg (subfield ρ ⊤) z
      have hu := mul_nonneg (Int.natCast_nonneg n) ha
      rw [large, Nat.cast_one, one_mul]
      split
      · omega
      by_cases hz : relative ρ U C z = 0
      · rw [h.relative_zero hc ρ hρ hz, h.relative_zero hc ρ hρ hz]
        omega
      have hd := mul_le_mul_of_nonneg_left (show 1 ≤ relative ρ U C z by omega)
        (Int.natCast_nonneg n)
      omega)
  have ht : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hu : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
  have hg : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hd : (Module.finrank ℚ (subfield ρ H) : ℝ) = Module.finrank ℚ M / (Nat.card H : ℝ) := by
    rw [eq_div_iff hH.ne', mul_comm, ← Nat.cast_mul, subfield_degree ρ hρ]
  rw [hd, Subgroup.card_top, Nat.cast_one, one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp

end TruthMines.ZetaMultiplicity.Involutions

end

/-!
## ProjectiveFrobenius
-/

section

/-! # Transporting Frobenius pairs and the even projective quotient -/


open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem FrobeniusPair.map {Γ : Type} [Group Γ] {C U : Subgroup Γ} (h : FrobeniusPair C U)
    (ι : Γ →* G) (hi : Function.Injective ι) : FrobeniusPair (C.map ι) (U.map ι) := by
  constructor
  · exact (Subgroup.map_mono h.normalizes).trans (Subgroup.le_normalizer_map ι)
  · rintro _ _ ⟨c, hc, rfl⟩ hn ⟨u, hu, rfl⟩ he
    rw [← map_mul, ← map_mul] at he
    rw [h.free hc (fun e => hn (by rw [e, map_one])) hu (hi he), map_one]

namespace Odd

variable {F : Type} [Field F]

theorem proj_injective [CharP F 2] : Function.Injective (proj F) := by
  intro x y he
  rcases proj_eq_iff.mp he with h | h
  · exact h
  · rw [h]
    apply Subtype.ext
    ext i j
    exact CharTwo.neg_eq _

end Odd

end TruthMines.ZetaMultiplicity

end

/-!
## EvenFrobenius
-/

section

/-! # The Frobenius pair in the even special linear group -/


open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

theorem FrobeniusPair.of_map {G Γ : Type} [Group G] [Group Γ] {C U : Subgroup G}
    {f : G →* Γ} (h : FrobeniusPair (C.map f) (U.map f)) (hi : Function.Injective f) :
    FrobeniusPair C U := by
  constructor
  · intro c hc
    apply Subgroup.mem_normalizer_iff.mpr
    intro u
    rw [← Subgroup.mem_map_iff_mem hi, ← Subgroup.mem_map_iff_mem hi (x := c*u*c⁻¹),
      map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp
      (h.normalizes ((Subgroup.mem_map_iff_mem hi).mpr hc)) _
  · intro c u hc hn hu he
    apply hi
    rw [map_one]
    exact h.free ((Subgroup.mem_map_iff_mem hi).mpr hc)
      (fun he => hn (hi (he.trans (map_one f).symm))) ((Subgroup.mem_map_iff_mem hi).mpr hu)
      (by rw [← map_mul, ← map_mul, he])

namespace Split

variable {F : Type} [Field F] [CharP F 2]

theorem frobenius : FrobeniusPair (torus F) (Odd.translations F) :=
  (Odd.affine_pair (le_refl (Odd.T F))).of_map Odd.proj_injective

end Split

end TruthMines.ZetaMultiplicity

end

/-!
## Parity in intermediate affine groups

For U ≤ K ≤ B, K is generated by U and C = K ∩ T. Both |C| and |T|
are odd. Modulo two the affine character identity replaces K−B by
C−T. Adjoining the same reflection to C and T shows that the latter
difference is even in the permutation-character lattice.
-/

section

open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G]

def RespectsFixed (m : Subgroup G → ℤ) : Prop :=
  ∀ (A B C D : Subgroup G) (a b c d : ℕ),
    (∀ g, a * fixed g A + b * fixed g B = c * fixed g C + d * fixed g D) →
      (a:ℤ)*m A + b*m B = (c:ℤ)*m C + d*m D

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {K C : Subgroup SL(2,F)} {m : Subgroup SL(2,F) → ℤ}

private theorem reflect_toral (hc : C ≤ torus F) :
    ∃ D : Subgroup SL(2,F), ∀ g, 2 * fixed g D = fixed g C + transporters g (anti 1) := by
  have hn : anti (1:Fˣ) ∉ C := by
    intro h
    obtain ⟨a,ha⟩ := hc h
    exact upper_ne_anti _ _ ha
  have he (c : SL(2,F)) (h : c ∈ C) : anti 1 * c = c⁻¹ * anti 1 := by
    obtain ⟨a,rfl⟩ := hc h
    rw [anti_upper,upper_inv,neg_zero,upper_anti,mul_one,one_mul]
  have hj : anti (1:Fˣ) * anti 1 = 1 := (involution_iff _).mpr rfl
  apply reflection_coset hj C hn he
  intro c h
  have hh : c * anti 1 ≠ 1 := fun e => hn
    (by rw [← inv_eq_of_mul_eq_one_right e]; exact C.inv_mem h)
  have hn' : anti (1:Fˣ) ≠ 1 := fun e => hn (by rw [e]; exact C.one_mem)
  apply involutions.single hh _ hn' hj
  rw [mul_assoc, ← mul_assoc (anti 1), he _ h, mul_assoc, hj, mul_one, mul_inv_cancel]

omit [Fintype F] [CharP F 2] in
theorem sup_translations (hu : Odd.translations F ≤ K) (hb : K ≤ borel F) :
    (K ⊓ torus F) ⊔ Odd.translations F = K := by
  refine le_antisymm (sup_le inf_le_left hu) fun g hg => ?_
  obtain ⟨a,b,rfl⟩ := hb hg
  have ht : upper a 0 * upper 1 ((a:F)⁻¹*b) = upper a b := by
    rw [upper_mul]
    simp
  have hh : upper 1 ((a:F)⁻¹*b) ∈ Odd.translations F := ⟨_,rfl⟩
  have ha : upper a 0 ∈ K := by
    rw [← ht] at hg
    simpa using K.mul_mem hg (K.inv_mem (hu hh))
  rw [← ht]
  exact Subgroup.mul_mem_sup ⟨ha,a,rfl⟩ hh

private theorem affine_mod_two (hm : RespectsFixed m) (hc : C ≤ torus F) :
    2 ∣ m C + m (Odd.translations F) - m ⊥ - m (C ⊔ Odd.translations F) := by
  have hf : FrobeniusPair C (Odd.translations F) :=
    ⟨hc.trans frobenius.normalizes, fun _ _ h => frobenius.free (hc h)⟩
  have he := hm C (Odd.translations F) ⊥ (C ⊔ Odd.translations F)
    (Nat.card C) 1 1 (Nat.card C) (fun g => by simpa only [one_mul] using hf.relation g)
  have ho : ¬2 ∣ Nat.card C := by
    intro h
    have hh := dvd_trans h (Subgroup.card_dvd_of_le hc)
    rw [card_torus,Fintype.card_units] at hh
    have := even_size F
    have := Fintype.card_pos (α := F)
    omega
  obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp (mt Even.two_dvd ho)
  simp only [ht,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul] at he
  exact ⟨t * (m (C ⊔ Odd.translations F) - m C), by linear_combination he⟩

theorem affine_parity (hm : RespectsFixed m) (hu : Odd.translations F ≤ K) (hb : K ≤ borel F) :
    2 ∣ m K - m (borel F) := by
  let C := K ⊓ torus F
  have hc : C ≤ torus F := inf_le_right
  obtain ⟨A,hA⟩ := reflect_toral hc
  obtain ⟨D,hD⟩ := reflect_toral (le_refl (torus F))
  have he := hm A (torus F) D C 2 1 2 1 (fun g => by rw [hA, hD]; omega)
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul] at he
  have ha := affine_mod_two hm hc
  have hd := affine_mod_two hm (le_refl (torus F))
  have ht : torus F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨a,0,rfl⟩
  have hl : Odd.translations F ≤ borel F := hu.trans hb
  have hsup := sup_translations hl le_rfl
  rw [inf_eq_right.mpr ht] at hsup
  rw [hsup] at hd
  rw [show C ⊔ Odd.translations F = K from sup_translations hu hb] at ha
  omega

end Split

end TruthMines.ZetaMultiplicity

end

/-!
## SmallStabilizers
-/

section

/-! # The normalized multiplicity bound in characteristic two -/


open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]

section
variable (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [CharP F 2] in
private theorem normalized (n : ℕ) :
    (n : ℝ) * ((1 - 1 / (Nat.card (Odd.translations F) : ℝ)) / Nat.card (torus F)) +
      1 / Nat.card SL(2,F) =
      (n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F) := by
  rw [card_torus, Odd.card_translations, card_field F]
  have hu : (0 : ℝ) < Fintype.card Fˣ := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  ring

include hρ

theorem fixed_certificate (H : Subgroup SL(2,F)) (n : ℕ) :
    1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) ≤
      certifiedDensity (subfield ρ H) (n+1) := by
  rw [← normalized]
  exact involutions.fixed_loss frobenius ρ hρ H n

end

variable {H : Subgroup SL(2,F)} {n : ℕ}

omit [CharP F 2] in
theorem fixed_gap (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    n * (Fintype.card Fˣ * (Fintype.card F+1)) + 1 < H.index := by
  let B := Fintype.card Fˣ * (Fintype.card F+1)
  have he : Nat.card SL(2,F) = Fintype.card F * B := by
    rw [card_SL₂, ← Fintype.card_units, mul_assoc]
  have hl : Nat.card H < B := by
    have hu : 0 < Fintype.card Fˣ := Fintype.card_pos
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn)
      (h.trans_le (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hu)))
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.card H)
  rw [H.card_mul_index, he]
  calc
    _ = n * Nat.card H * B + Nat.card H := by unfold B; ring
    _ < n * Nat.card H * B + B := Nat.add_lt_add_left hl _
    _ = (n * Nat.card H + 1) * B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

omit [CharP F 2] in
theorem fixed_positive (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    0 < 1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) := by
  have he := Nat.mul_lt_mul_of_pos_left (fixed_gap hn h) (Nat.card_pos (α := H))
  rw [H.card_mul_index] at he
  have hg : (0 : ℝ) < Nat.card SL(2,F) := by exact_mod_cast Nat.card_pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : (Nat.card SL(2,F) : ℝ) =
      Fintype.card F * ((Fintype.card Fˣ : ℝ) * (Fintype.card F+1)) := by
    rw [card_SL₂, ← Fintype.card_units, mul_assoc]; push_cast; rfl
  have hd : (Nat.card SL(2,F) : ℝ) / Fintype.card F =
      (Fintype.card Fˣ : ℝ) * (Fintype.card F+1) := by
    rw [hs, mul_div_cancel_left₀ _ hq.ne']
  rw [sub_pos]
  apply (mul_lt_mul_iff_left₀ hg).mp
  rw [one_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hg.ne', div_mul_eq_mul_div,
    mul_div_assoc, hd]
  exact_mod_cast he

theorem fixed_positive_certificate (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    0 < certifiedDensity (subfield ρ H) (n+1) :=
  (fixed_positive hn h).trans_le (fixed_certificate ρ hρ H n)

end TruthMines.ZetaMultiplicity.Split

end

/-!
## The square map on SL₂ in even characteristic

After excluding the solutions of g² = 1, the square map is a permutation.
On its exceptional fiber the two off-diagonal entries are free and the
common diagonal entry is uniquely determined.
-/

section

open scoped MatrixGroups Classical
open Matrix Finset

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

theorem card_square_one (F : Type) [Field F] [Fintype F] [CharP F 2] :
    Fintype.card {g : SL(2,F) // g*g = 1} = Fintype.card F * Fintype.card F := by
  let f : {g : SL(2,F) // g*g = 1} → F × F := fun g => (g.val 0 1, g.val 1 0)
  have hs : Function.Injective (fun t : F => t^2) := fun a b he =>
    (eq_or_eq_neg_of_sq_eq_sq a b he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  rw [← Fintype.card_prod]
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    obtain ⟨hb,hc⟩ := Prod.mk.inj (show (x 0 1, x 1 0) = (y 0 1, y 1 0) from h)
    have h₁ := (involution_iff x).mp hx
    have h₂ := (involution_iff y).mp hy
    have ha := x.property.trans y.property.symm
    rw [det_fin_two, det_fin_two, ← h₁, ← h₂, hb, hc] at ha
    have he : x 0 0 = y 0 0 := hs (by simpa only [sq] using sub_left_inj.mp ha)
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact he
    · exact hb
    · exact hc
    · exact h₁.symm.trans (he.trans h₂)
  · rintro ⟨b,c⟩
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective hs (1+b*c)
    change a^2 = 1+b*c at ha
    let x : SL(2,F) := ⟨!![a,b;c,a], by simp [← sq, ha]⟩
    exact ⟨⟨x, (involution_iff _).mpr rfl⟩, rfl⟩

private def squarePerm (g : SL(2,F)) : SL(2,F) :=
  if g*g = 1 then g else g*g

private theorem bijective_squarePerm : Function.Bijective (squarePerm (F := F)) := by
  apply Finite.surjective_iff_bijective.mp
  intro g
  by_cases hg : g*g = 1
  · exact ⟨g, ite_eq_left hg⟩
  obtain ⟨k,hk⟩ := odd_order (mt (involution_iff _).mpr hg)
  have he : g^(k+1) * g^(k+1) = g := by
    rw [← pow_add, show k+1+(k+1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have hn : g^(k+1) * g^(k+1) ≠ 1 := fun h => hg (by rw [← he, h, one_mul])
  exact ⟨_, (ite_eq_right hn).trans he⟩

theorem square_sum (f : SL(2,F) → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    ∑ g, f (g*g) - ∑ g, f g =
      (Fintype.card F + 1 : ℝ) *
        (Fintype.card F * f 1 - ∑ x : Odd.translations F, f x.val) := by
  let d := f 1 - f (upper 1 1)
  have ha (g : SL(2,F)) :
      f (g*g) - f (squarePerm g) =
        (if g*g = 1 then d else 0) - (if g = 1 then d else 0) := by
    by_cases he : g = 1
    · simp [he, squarePerm]
    by_cases hg : g*g = 1
    · simp [squarePerm, hg, he, d, hf (single he hg)]
    simp [squarePerm, hg, he]
  have hu (x : Odd.translations F) :
      f 1 - f x.val = d - (if x = 1 then d else 0) := by
    by_cases he : x = 1
    · simp [he]
    have hn : x.val ≠ 1 := fun h => he (Subtype.ext h)
    rw [ite_eq_right he, sub_zero, ← hf (single hn (involutions.square x.val x.property))]
  have hh := congrArg (fun y : Odd.translations F → ℝ => ∑ i, y i) (funext hu)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ite_true, Fintype.card_eq_nat_card, Odd.card_translations] at hh
  rw [Nat.card_eq_fintype_card] at hh
  have he := Equiv.sum_comp (Equiv.ofBijective _ bijective_squarePerm) f
  change ∑ g, f (squarePerm g) = _ at he
  rw [← he, ← sum_sub_distrib]
  simp only [ha, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_filter, sum_const, ← Fintype.card_subtype, card_square_one, nsmul_eq_mul,
    Nat.cast_mul, hh]
  ring

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Multiplicity one on restriction to the translations

For an irreducible representation of SL₂(q) the codimension of the
translation invariants is at most q−1. By the Frobenius relation the
codimension is a multiple of q−1, so only 0 and q−1 can occur.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

theorem coset_average (H : Subgroup G) [Fintype H] (i : Irr ℂ G) :
    ∑ x : H, (i.rep.character x.val).re = (Nat.card H:ℝ) * (cosetRep H).mult i := by
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := (i.rep.restrict H).ρ.card_inv_mul_sum_char_eq_finrank
  have hh := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) he
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hh
  rw [mult, pair_comm, cosetRep, pair_perm]
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using! congrArg Complex.re hh

theorem regular_mult (i : Irr ℂ G) : (cosetRep (⊥ : Subgroup G)).mult i = i.rep.dim := by
  rw [mult, pair_comm, cosetRep, pair_perm_of_le_ker _ _ bot_le]

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem translation_degree (i : Irr ℂ SL(2,F)) :
    i.rep.dim ≤ Fintype.card Fˣ + (cosetRep (Odd.translations F)).mult i := by
  have hi := Indicator.le_one i.rep i.irred
  have hs := square_sum (fun g => (i.rep.character g).re) (by
    intro x y he
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    rw [← hg,i.rep.character_conj])
  have hg : 0 ≤ ∑ g, (i.rep.character g).re := by
    let : Invertible (Nat.card SL(2,F) : ℂ) := invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have he := i.rep.ρ.card_inv_mul_sum_char_eq_finrank
    have hh := congrArg (fun z : ℂ => (Nat.card SL(2,F) : ℂ) * z) he
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hh
    change 0 ≤ ∑ g, (i.rep.ρ.character g).re
    rw [← Complex.re_sum, hh]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    positivity
  rw [Complex.re_sum,card_SL₂,← Fintype.card_units] at hi
  rw [character_one, Complex.natCast_re, coset_average, Odd.card_translations] at hs
  push_cast at hi
  have hp : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  suffices (i.rep.dim:ℝ) ≤ Fintype.card Fˣ + ((cosetRep (Odd.translations F)).mult i:ℝ) by
    exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card F + 1:ℝ) * Fintype.card F by positivity)
  linarith only [hi,hs,hg]

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Multiplicity estimates for restrictions to abelian subgroups

Each multiplicity r contributes r² to the self-pairing. The two
bounds r² ≥ r and r² + 2 ≥ 3r will force multiplicity one on one of
the two tori. In the equality case the invariants of every subgroup
are bounded by its index.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity

section
variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsMulCommutative G] (A : Artin ℂ G)

theorem abelian_pair :
    A.dim ≤ A.pair A ∧ 3 * A.dim ≤ A.pair A + 2 * Nat.card G := by
  let := Fintype.ofFinite (Irr ℂ G)
  have hc : Nat.card G = Fintype.card (Irr ℂ G) := by
    have e := dim_decomp (cosetRep (⊥ : Subgroup G)) univ (subset_univ _)
    simp_rw [regular_mult, fun i : Irr ℂ G => i.irred.dim_of_comm] at e
    simpa [cosetRep, dim_perm] using e
  rw [hc, dim_decomp A univ (subset_univ _), pair_decomp A A univ (subset_univ _)]
  simp_rw [fun i : Irr ℂ G => i.irred.dim_of_comm, mul_one]
  constructor
  · exact sum_le_sum fun i _ => Nat.le_mul_self _
  · rw [mul_sum, ← card_univ, mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : A.mult i ≤ 1
    · interval_cases A.mult i <;> decide
    nlinarith

theorem pair_le_dimension (h : A.pair A ≤ A.dim) (B : Artin ℂ G) :
    B.pair A ≤ B.dim := by
  let := Fintype.ofFinite (Irr ℂ G)
  rw [pair_decomp A A univ (subset_univ _), dim_decomp A univ (subset_univ _)] at h
  simp_rw [fun i : Irr ℂ G => i.irred.dim_of_comm, mul_one] at h
  rw [pair_decomp B A univ (subset_univ _), dim_decomp B univ (subset_univ _)]
  apply sum_le_sum
  intro i hi
  rw [i.irred.dim_of_comm]
  apply Nat.mul_le_mul_left
  by_contra! hne
  exact h.not_gt (sum_lt_sum (fun j _ => Nat.le_mul_self _) ⟨i,hi,by nlinarith⟩)

end

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    {C N : Subgroup G} [IsMulCommutative N]

theorem restriction_bound (hle : C ≤ N) (i : Irr ℂ G)
    (h : (i.rep.restrict N).pair (i.rep.restrict N) ≤ i.rep.dim) :
    Nat.card C * (cosetRep C).mult i ≤ Nat.card N := by
  let K := C.subgroupOf N
  have he := pair_le_dimension (i.rep.restrict N) h (cosetRep K)
  rw [cosetRep, dim_perm, pair_perm] at he
  have hs : (i.rep.restrict C).ρ.invariants =
      ((i.rep.restrict N).restrict K).ρ.invariants := by
    ext x
    constructor
    · intro hx g
      exact hx ⟨g.val.val, g.prop⟩
    · intro hx g
      exact hx ⟨⟨g.val,hle g.prop⟩,g.prop⟩
  have hc : Nat.card K = Nat.card C := by
    rw [← Subgroup.card_map_of_injective (K := K) N.subtype_injective]
    exact congrArg (fun S : Subgroup G => Nat.card S) (Subgroup.map_subgroupOf_eq_of_le hle)
  rw [mult, Artin.pair_comm, cosetRep, pair_perm, hs, ← hc]
  exact (Nat.mul_le_mul_left _ he).trans_eq K.card_mul_index

end TruthMines.ZetaMultiplicity

end

/-!
## TranslationKernel
-/

section

/-! # Translation invariance forces a trivial action -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem translations_kernel (K : Subgroup SL(2,F)) [K.Normal]
    (h : Odd.translations F ≤ K) : K = ⊤ := by
  have ht (x : F) : upper 1 x ∈ K := h (show upper 1 x ∈ Odd.translations F from ⟨x,rfl⟩)
  have he : anti (1 : Fˣ) ≠ 1 := by
    intro he
    have hu := congrArg (fun g : SL(2,F) => g.val 0 0) he
    simp [anti] at hu
  obtain ⟨g, hg⟩ := isConj_iff.mp (single he ((involution_iff _).mpr rfl))
  have hm : anti (1 : Fˣ) ∈ K := by
    rw [← hg]
    exact Subgroup.Normal.conj_mem inferInstance _ (ht 1) _
  exact Odd.generated_by_translations ht hm (by simp [anti])

variable [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem top_mult (i : Irr ℂ SL(2,F))
    (h : (cosetRep (Odd.translations F)).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i) :
    (cosetRep (⊤ : Subgroup SL(2,F))).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm,
    pair_perm_of_le_ker _ _ bot_le] at h
  have he : (i.rep.restrict (Odd.translations F)).ρ.invariants = ⊤ :=
    Submodule.eq_top_of_finrank_eq h
  have hk : Odd.translations F ≤ i.rep.ρ.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    have hx : x ∈ (i.rep.restrict (Odd.translations F)).ρ.invariants := by rw [he]; trivial
    exact hx ⟨g,hg⟩
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep,
    pair_perm_of_le_ker _ _ (translations_kernel _ hk).symm.le,
    pair_perm_of_le_ker _ _ bot_le]

end TruthMines.ZetaMultiplicity.Split

end

/-!
## The irreducible degree bound for SL₂(q) in characteristic two

Every coset of the split dihedral subgroup contains an involution
or the identity. Balance the diagonal entries by a square root when
their product is nonzero, and switch columns otherwise. Thus the
split dihedral coset representation is multiplicity-free. Twice its
multiplicity is the sum of the translation and Borel multiplicities.
This bounds the translation invariants by two dimensions.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

omit [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)] in
private theorem balance {x y : F} (h : x*y ≠ 0) :
    ∃ a : Fˣ, x * a = y * (↑a⁻¹ : F) := by
  have hs : Function.Surjective (fun z : F => z^2) := by
    apply Finite.surjective_of_injective
    intro u v he
    exact (eq_or_eq_neg_of_sq_eq_sq u v he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨z, hz⟩ := hs (y / x)
  change z ^ 2 = y / x at hz
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  have hn : z ≠ 0 := by
    intro e
    exact div_ne_zero hy hx (by rw [← hz, e, zero_pow (by decide : 2 ≠ 0)])
  refine ⟨Units.mk0 z hn, ?_⟩
  apply mul_right_cancel₀ hn
  change x * z * z = y * (↑(Units.mk0 z hn)⁻¹ : F) * z
  rw [mul_assoc, ← sq, hz, mul_div_cancel₀ _ hx, mul_assoc]
  simp [hn]

theorem dihedral_mult (i : Irr ℂ SL(2,F)) : (cosetRep (dihedral F)).mult i ≤ 1 := by
  apply Reflected.mult _ i
  intro g
  by_cases hd : g 0 0 * g 1 1 = 0
  · have hn : g 1 0 * g 0 1 ≠ 0 := by
      intro he
      have hh := Odd.det_entries g
      rw [hd, mul_comm, he, sub_zero] at hh
      exact zero_ne_one hh
    obtain ⟨a, ha⟩ := balance hn
    refine ⟨anti a, .inr ⟨a,rfl⟩, (involution_iff _).mpr ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [anti, CharTwo.neg_eq] using ha.symm
  obtain ⟨a, ha⟩ := balance hd
  refine ⟨upper a 0, .inl ⟨a,rfl⟩, (involution_iff _).mpr ?_⟩
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simpa [upper] using ha

theorem twice_dihedral (i : Irr ℂ SL(2,F)) :
    2 * (cosetRep (dihedral F)).mult i =
      (cosetRep (Odd.translations F)).mult i + (cosetRep (borel F)).mult i := by
  have hm := mult_identity ⊥ (borel F) (dihedral F) (torus F)
    1 (Fintype.card F) 2 (Fintype.card Fˣ) (fun g => by
      simpa only [one_mul] using fixed_relation g) i
  have ht : torus F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨a,0,rfl⟩
  have hu : Odd.translations F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨1,a,rfl⟩
  have he := sup_translations hu le_rfl
  rw [inf_eq_right.mpr ht] at he
  have hf := mult_identity (torus F) (Odd.translations F) ⊥ (torus F ⊔ Odd.translations F)
    (Nat.card (torus F)) 1 1 (Nat.card (torus F)) (fun g => by
      simpa only [one_mul] using frobenius.relation g) i
  rw [he,card_torus] at hf
  rw [card_field F,add_mul] at hm
  omega

theorem translation_mult (i : Irr ℂ SL(2,F)) :
    (cosetRep (Odd.translations F)).mult i ≤ 2 := by
  have := dihedral_mult i
  have := twice_dihedral i
  omega

theorem degree_le (i : Irr ℂ SL(2,F)) : i.rep.dim ≤ Fintype.card F + 1 := by
  rw [card_field]
  have := translation_mult i
  have := translation_degree i
  omega

theorem degree_model (i : Irr ℂ SL(2,F)) :
    (cosetRep (⊤ : Subgroup SL(2,F))).mult i = i.rep.dim ∨
    i.rep.dim = Fintype.card Fˣ + (cosetRep (Odd.translations F)).mult i := by
  by_cases he : (cosetRep (Odd.translations F)).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i
  · exact Or.inl ((top_mult i he).trans (regular_mult i))
  have hl := coset_antitone (show ⊥ ≤ Odd.translations F from bot_le) i
  have hd := Int.le_of_dvd (sub_pos.mpr (Int.ofNat_lt.mpr (lt_of_le_of_ne hl he)))
    (frobenius.divides_mult i)
  rw [card_torus, regular_mult] at hd
  have := translation_degree i
  right
  omega

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Multiplicities under generation of subgroups

If the entire space of U-invariants is fixed by each of two larger
subgroups, it is fixed by the subgroup they generate.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    {U J K : Subgroup G}

private theorem coset_fixes (i : Irr ℂ G) (h : U ≤ K)
    (he : (cosetRep K).mult i = (cosetRep U).mult i) :
    (i.rep.restrict K).ρ.invariants = (i.rep.restrict U).ρ.invariants := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm, pair_perm] at he
  apply Submodule.eq_of_le_of_finrank_eq _ he
  intro x hx g
  exact hx ⟨g.val,h g.prop⟩

theorem coset_span (i : Irr ℂ G) (hk : U ≤ K) (hj : U ≤ J)
    (h₁ : (cosetRep K).mult i = (cosetRep U).mult i)
    (h₂ : (cosetRep J).mult i = (cosetRep U).mult i) :
    (cosetRep (K ⊔ J)).mult i = (cosetRep U).mult i := by
  apply le_antisymm (coset_antitone (hk.trans le_sup_left) i)
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm, pair_perm]
  apply Submodule.finrank_mono
  intro x hx g
  let S : Subgroup G :=
    { carrier := {a | i.rep.ρ a x = x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change i.rep.ρ a x = x at ha
        change i.rep.ρ b x = x at hb
        change i.rep.ρ (a*b) x = x
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change i.rep.ρ a x = x at ha
        change i.rep.ρ a⁻¹ x = x
        have h := congrArg (i.rep.ρ a⁻¹) ha
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h
        exact h.symm }
  have hk' : K ≤ S := by
    intro a ha
    rw [← coset_fixes i hk h₁] at hx
    exact hx ⟨a,ha⟩
  have hj' : J ≤ S := by
    intro a ha
    rw [← coset_fixes i hj h₂] at hx
    exact hx ⟨a,ha⟩
  exact (sup_le hk' hj' : K ⊔ J ≤ S) g.prop

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem repeated_degree (hn : 2 ≤ (cosetRep H).mult i) :
    i.rep.dim = Nat.card (torus F) + (cosetRep (Odd.translations F)).mult i := by
  rw [card_torus]
  refine (degree_model i).resolve_left fun he => ?_
  have h := coset_antitone (show ⊥ ≤ H from bot_le) i
  rw [regular_mult] at h
  have hp : 0 < (cosetRep (⊤ : Subgroup SL(2,F))).mult i := by omega
  have hd : i.rep.dim ≤ 1 := by
    simpa only [cosetRep, dim_perm, Subgroup.index_top] using
      (i.irred.dim_le_of_pair_pos (B := cosetRep (⊤ : Subgroup SL(2,F))) hp)
  omega

end Split
end TruthMines.ZetaMultiplicity

end
