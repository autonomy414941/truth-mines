module

public import TruthMines.Results.ZetaMultiplicity.TwoTori
import all TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.LinearCore

/-!
# Full Constituent Multiplicities in Characteristic Two

Split parts, diagonal and involution counts, mixed centralizers, ambient tori, nonsplit multiplicity bounds, fixed detection, and `Split.constituent_density`.
-/

@[expose] public noncomputable section
/-!
## Replacing split tori by affine subgroups

For each split part first conjugate it into the standard diagonal group
and then adjoin all translations. The two correction terms from these
operations combine with the number of involutions into an integer
multiple of the relative order.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D K J : Subgroup SL(2,F)} {a : Subgroup SL(2,F) → ℤ}

def IsSplit (C : Subgroup SL(2,F)) : Prop :=
  ∃ g : SL(2,F), C.map (MulAut.conj g).toMonoidHom ≤ torus F

structure AffineOver (C K : Subgroup SL(2,F)) : Prop where
  lower : translations F ≤ K
  upper : K ≤ borel F
  relation : ∀ a : Subgroup SL(2,F) → ℤ, ClassAverages a →
    (Nat.card C : ℤ) * (a C - a K) = a ⊥ - a (translations F)

omit [Fintype F] [CharP F 2] in
theorem split_bot : IsSplit (⊥ : Subgroup SL(2,F)) := ⟨1,by simp⟩

omit [Fintype F] [CharP F 2] in
theorem translations_le_borel : translations F ≤ borel F := by
  rintro _ ⟨a,rfl⟩
  exact ⟨1,a,rfl⟩

theorem IsSplit.affine (h : IsSplit C) : ∃ K, AffineOver C K := by
  obtain ⟨g,hg⟩ := h
  let e := (MulAut.conj g).toMonoidHom
  let T := C.map e
  have ht : T ≤ torus F := hg
  have hb : T ≤ borel F := by
    intro x hx
    obtain ⟨a,rfl⟩ := ht hx
    exact ⟨a,0,rfl⟩
  refine ⟨T ⊔ translations F, le_sup_right, sup_le hb translations_le_borel, ?_⟩
  intro a ha
  have hf : FrobeniusPair T (translations F) :=
    ⟨ht.trans frobenius.normalizes, fun _ _ h => frobenius.free (ht h)⟩
  have he := ha.respects T (translations F) ⊥ (T ⊔ translations F) (Nat.card T) 1 1
    (Nat.card T) (fun g => by simpa only [one_mul] using hf.relation g)
  have hc : Nat.card T = Nat.card C := Subgroup.card_map_of_injective
    (show Function.Injective e from (MulAut.conj g).injective)
  rw [hc, show a T = a C from ha.conjugate g C, Nat.cast_one, one_mul, one_mul] at he
  linear_combination he

omit [CharP F 2] in
theorem AffineOver.mean (h : AffineOver C K) (ha : ClassAverages a) {w : ℤ}
    (hw : (Nat.card (torus F) : ℤ) * w = a ⊥ - a (translations F)) :
    (a C : ℝ) = a K + (1 / (Nat.card C : ℝ)) * Nat.card (torus F) * w := by
  have he : (Nat.card C : ℝ) * ((a C : ℝ) - a K) = (Nat.card (torus F) : ℝ) * w := by
    exact_mod_cast (h.relation _ ha).trans hw.symm
  have hc : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  field_simp
  linear_combination he

theorem TwoTori.split (h : TwoTori H C D) (hc : AffineOver C K) (hd : AffineOver D J)
    (ha : ClassAverages a) {w : ℤ}
    (hw : (Nat.card (torus F) : ℤ) * w = a ⊥ - a (translations F)) :
    2 * (Nat.card H : ℤ) * a H = (Nat.card H : ℤ) * (a K + a J) +
      2 * ((Nat.card (torus F) : ℤ) - invCount H) * w := by
  rw [h.balance ha hw]
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hq : (Fintype.card F : ℝ) = Nat.card (torus F) + (1 : ℝ) := by
    rw [card_torus]
    exact_mod_cast card_field F
  rw [hc.mean ha hw, hd.mean ha hw, hq]
  linear_combination (Nat.card (torus F) : ℝ) * (w : ℝ) * h.size

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Recognizing split torus parts

An upper triangular element of nonzero trace has a diagonal conjugate.
Everything commuting with it is upper triangular and becomes diagonal
under the same conjugation.
-/

section

open scoped MatrixGroups Classical
open Matrix

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {g x y : SL(2,F)}

omit [Fintype F] in
theorem diag_difference {a : Fˣ} {b : F} (h : tr (upper a b) ≠ 0) :
    (↑a⁻¹ : F) ≠ a := by
  intro e
  apply h
  rw [tr_zero, involution_iff]
  exact e.symm

omit [Fintype F] in
theorem upper_regular (a : Fˣ) (ha : a ≠ 1) (b : F) : tr (upper a b) ≠ 0 := by
  intro h
  have he : (a : F) = ↑a⁻¹ := (involution_iff _).mp ((tr_zero _).mp h)
  have hs : (a : F)^2 = (1 : F)^2 := by rw [one_pow,sq,← Units.mul_inv a,he]
  exact ha (Units.ext ((eq_or_eq_neg_of_sq_eq_sq _ _ hs).elim id (fun e => e.trans (CharTwo.neg_eq _))))

omit [Fintype F] in
theorem cent_borel (hx : x ∈ borel F) (hr : tr x ≠ 0) : cent x ≤ borel F := by
  obtain ⟨a,b,rfl⟩ := hx
  intro g hg
  have he := congrArg (fun y : SL(2,F) => y.val 1 0) (mem_cent.mp hg).eq
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at he
  simp [upper] at he
  have hz : g 1 0 = 0 := by
    by_contra hn
    rw [mul_comm (g 1 0)] at he
    exact diag_difference hr (mul_right_cancel₀ hn (by simpa using he))
  obtain ⟨a,ha⟩ := Odd.upper_of_zero hz
  exact ⟨a,_,ha.symm⟩

omit [Fintype F] in
theorem cent_torus {a : Fˣ} (hr : tr (upper a 0) ≠ 0) : cent (upper a 0) = torus F := by
  ext g
  constructor
  · intro hg
    obtain ⟨c,b,rfl⟩ := cent_borel ⟨a,0,rfl⟩ hr hg
    have he := (mem_cent.mp hg).eq
    rw [upper_mul,upper_mul] at he
    have hb := (upper_inj he).2
    simp only [zero_mul,add_zero,mul_zero,zero_add] at hb
    refine ⟨c,?_⟩
    have hz : b = 0 := by
      by_contra hn
      rw [mul_comm b] at hb
      exact diag_difference hr (mul_right_cancel₀ hn hb.symm)
    rw [hz]
  · rintro ⟨c,rfl⟩
    apply mem_cent.mpr
    rw [Commute, SemiconjBy, upper_mul,upper_mul,mul_comm a]
    simp

theorem SemisimpleCentralizer.split_of_borel (h : SemisimpleCentralizer H C)
    (hx : x ∈ C) (hn : x ≠ 1) (hg : IsConj x y) (hy : y ∈ borel F) : IsSplit C := by
  obtain ⟨a,b,rfl⟩ := hy
  obtain ⟨w,hw⟩ := isConj_iff.mp hg
  have hr : tr (upper a b) ≠ 0 := by rw [← hw, ← MulAut.conj_apply, tr_conj]; exact h.regular hx hn
  have ha : a ≠ 1 := fun e => diag_difference hr (by simp [e])
  have hm : a ≠ -1 := fun e => ha (Units.ext (by
    simp only [e, Units.val_neg, Units.val_one, CharTwo.neg_eq]))
  obtain ⟨v,hv⟩ := isConj_iff.mp (hg.trans (conj_upper a ha hm b))
  refine ⟨v,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [h.eq hx hn] at hz
  rw [← cent_torus (upper_regular a ha 0), ← hv, mem_cent]
  exact (mem_cent.mp hz.2).map (MulAut.conj v)

theorem SemisimpleCentralizer.separate_split (h : SemisimpleCentralizer H C)
    (hc : ¬ IsSplit C) (hd : IsSplit D) : Disjoint (bundle H C) (bundle H D) := by
  obtain ⟨v,hv⟩ := hd
  apply Finset.disjoint_left.mpr
  intro y hy hz
  obtain ⟨hn,w,hw⟩ := mem_bundle.mp hy
  obtain ⟨_,u,hu⟩ := mem_bundle.mp hz
  obtain ⟨a,ha⟩ := hv (Subgroup.mem_map_of_mem _ hu)
  have he : IsConj (MulAut.conj w.val y.val) (MulAut.conj v (MulAut.conj u.val y.val)) :=
    (isConj_iff.mpr ⟨w.val,rfl⟩).symm.trans
      ((isConj_iff.mpr ⟨u.val,rfl⟩).trans (isConj_iff.mpr ⟨v,rfl⟩))
  exact hc (h.split_of_borel hw (fun e =>
    hn ((MulAut.conj w.val).injective (e.trans (map_one _).symm))) he ⟨a,0,ha⟩)

theorem diagonal_part (hq : 2 < Fintype.card F) :
    SemisimpleCentralizer ⊤ (torus F) := by
  have hc : 1 < Fintype.card Fˣ := by have := card_field F; omega
  have : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨a,ha⟩ := exists_ne (1 : Fˣ)
  have hr := upper_regular a ha 0
  exact ⟨_,Subgroup.mem_top _,hr,by rw [top_inf_eq,cent_torus hr]⟩

end TruthMines.ZetaMultiplicity.Split

end

/-!
## The ambient torus of a nonsplit part

Use the full group in the two-torus formula. Counting involutions
determines the order of the torus complementary to the diagonal one.
-/

section

open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C N : Subgroup SL(2,F)}

theorem invCount_top (F : Type) [Field F] [Fintype F] [CharP F 2] :
    1 + invCount (⊤ : Subgroup SL(2,F)) = Fintype.card F * Fintype.card F := by
  let G := (⊤ : Subgroup SL(2,F))
  let s := univ.filter (fun y : G => y.val * y.val = 1)
  have he : s = insert 1 (invSet G) := by
    ext x
    have hh : x = 1 ↔ x.val = 1 := ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
    simp only [s,mem_filter,mem_univ,true_and,mem_insert,mem_invSet,hh]
    by_cases h : x.val = 1 <;> simp [h]
  have h₁ : (1 : G) ∉ invSet G := fun h => (mem_invSet.mp h).1 rfl
  have ec : {y : G // y.val * y.val = 1} ≃ {y : SL(2,F) // y*y = 1} :=
    { toFun := fun y => ⟨y.val.val,y.prop⟩
      invFun := fun y => ⟨⟨y.val,Subgroup.mem_top _⟩,y.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← card_square_one, ← Fintype.card_congr ec, Fintype.card_subtype,
    show univ.filter (fun y : G => y.val * y.val = 1) = _ from he,
    card_insert_of_notMem h₁, add_comm]

omit [Fintype F] in
theorem SemisimpleCentralizer.abelian (h : SemisimpleCentralizer H C) : IsMulCommutative C := by
  obtain ⟨x, _, ht, rfl⟩ := h
  exact ⟨⟨fun a b => Subtype.ext (comm_trans ht (mem_cent.mp a.prop.2) (mem_cent.mp b.prop.2))⟩⟩

omit [CharP F 2] in
theorem card_top_real (F : Type) [Field F] [Fintype F] :
    (Nat.card ↥(⊤ : Subgroup SL(2,F)) : ℝ) =
      Fintype.card F * ((Fintype.card F : ℝ) - 1) * (Fintype.card F + 1 : ℝ) := by
  rw [Subgroup.card_top, card_SL₂]
  push_cast [Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos)]
  rfl

theorem invCount_top_real (F : Type) [Field F] [Fintype F] [CharP F 2] :
    (1 : ℝ) + invCount (⊤ : Subgroup SL(2,F)) = (Fintype.card F : ℝ) * Fintype.card F := by
  exact_mod_cast invCount_top F

theorem TwoTori.card_other (h : TwoTori ⊤ N (torus F)) :
    Nat.card N = Fintype.card F + 1 := by
  have hs := h.size
  rw [card_top_real, invCount_top_real, card_torus, Fintype.card_units,
    Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), Nat.cast_one] at hs
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have ht := sub_pos.mpr hq
  have hn : (0 : ℝ) < Nat.card N := by exact_mod_cast Nat.card_pos
  field_simp at hs
  have he : (Nat.card N : ℝ) = Fintype.card F + (1 : ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt ht)
    linear_combination -hs
  exact_mod_cast he

theorem nonsplit_extension (hq : 2 < Fintype.card F) (h : TorusPart H C)
    (hn : ¬IsSplit C) :
    ∃ N, C ≤ N ∧ SemisimpleCentralizer ⊤ N ∧ TwoTori ⊤ N (torus F) := by
  obtain ⟨x,hx,ht,rfl⟩ := h.resolve_left (fun e => hn (e.symm ▸ split_bot))
  have hs : SemisimpleCentralizer ⊤ (cent x) :=
    ⟨x,Subgroup.mem_top _,ht,(top_inf_eq _).symm⟩
  have hu : ¬IsSplit (cent x) := by
    rintro ⟨g,hg⟩
    exact hn ⟨g,(Subgroup.map_mono inf_le_right).trans hg⟩
  have hd : IsSplit (torus F) := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    simpa using hy
  exact ⟨_,inf_le_right,hs,twoTori_of_disjoint hs (diagonal_part hq)
    (hs.separate_split hu hd)⟩

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Detecting high orders by differences of fixed-field orders

If a positive difference forces a specified multiplicity and bounds
its own size by that multiplicity, the two zero-count main terms
give a positive lower proportion.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]

theorem fixed_detection (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {H A L : Subgroup G} {n : ℕ} (hl : A < L)
    (hd : ∀ s, multiplicity (subfield ρ L) s < multiplicity (subfield ρ A) s →
      (n : ℤ) ≤ multiplicity (subfield ρ H) s ∧
        multiplicity (subfield ρ A) s ≤ multiplicity (subfield ρ H) s) :
    0 < certifiedDensity (subfield ρ H) n := by
  have he := (HasMass.fixedField ρ hρ A).sub (HasMass.fixedField ρ hρ L)
  have hh := he.certify (subfield ρ H) (n := n) (k := 1) Nat.one_pos (by
    intro s
    have hl := multiplicity_nonneg (subfield ρ L) s
    have hh := multiplicity_nonneg (subfield ρ H) s
    specialize hd s
    rw [large, Nat.cast_one, one_mul]
    split <;> omega)
  have hc : (Nat.card A : ℝ) < Nat.card L := by exact_mod_cast Subgroup.card_lt_of_lt hl
  have hp : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hk : (0 : ℝ) < Module.finrank ℚ (subfield ρ H) := by exact_mod_cast Module.finrank_pos
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr (div_lt_div_of_pos_left hm hp hc))
    (mul_pos (by norm_num) hk)) hh

namespace Split

open TruthMines.ZetaMultiplicity.Odd Involutions

private theorem compare_orders {h d n a b k w m : ℤ} (hh : 0 < h) (hn : 2 ≤ n) (ha : a ≤ 4)
    (he : 2 * h * n = h * a + 2 * d * 1)
    (hf : 2 * h * m = h * b + 2 * d * w)
    (h₁ : a ≤ 2 * k) (h₂ : 2 * k ≤ b) (hw : 1 ≤ w) :
    n ≤ m ∧ k ≤ m := by
  have hd : 0 ≤ d := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hw hd
  constructor <;> apply le_of_mul_le_mul_left _ hh <;> nlinarith

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C D K J A L : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [Fintype F] [CharP F 2] [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)] in
theorem borel_lt_top : borel F < ⊤ := by
  apply lt_of_le_of_ne le_top
  intro he
  have hm : anti (1 : Fˣ) ∈ borel F := he.symm ▸ Subgroup.mem_top _
  obtain ⟨a,b,h⟩ := hm
  have := congrArg (fun x : SL(2,F) => x.val 1 0) h
  simp [upper,anti] at this

include hρ in
theorem split_detection (h : TwoTori H C D) (hc : AffineOver C K) (hd : AffineOver D J)
    (hn : 2 ≤ (cosetRep H).mult i) (hk : K ≤ A) (hj : J ≤ A) (hb : A ≤ borel F)
    (hl : A < L) (hx : ∀ s, multiplicity (subfield ρ L) s < multiplicity (subfield ρ A) s →
      ((cosetRep K).mult i : ℤ) + (cosetRep J).mult i ≤ 2 * multiplicity (subfield ρ A) s) :
    0 < certifiedDensity (subfield ρ H) ((cosetRep H).mult i) := by
  apply fixed_detection ρ hρ hl
  intro s hs
  obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
  have hp := affine_le hv hc.lower hk hb
  have hq := affine_le hv hd.lower hj hb
  have ha := (coset_antitone hc.lower i).trans (translation_mult i)
  have hb' := (coset_antitone hd.lower i).trans (translation_mult i)
  have he := h.split hc hd (ClassAverages.cosets i) (w := 1) (by
    rw [regular_mult, repeated_degree hn]
    omega)
  have hf := h.split hc hd (ClassAverages.orders ρ hρ s)
    (w := relative ρ (translations F) (torus F) s) (by
    rw [subfield_bot_multiplicity]
    exact relative_mul frobenius ρ hρ s)
  have hw : 1 ≤ relative ρ (translations F) (torus F) s := by
    have := relative_nonneg frobenius ρ hρ s
    by_contra! h
    have hz := relative_zero involutions frobenius ρ hρ (show relative ρ (translations F)
      (torus F) s = 0 by omega)
    rw [hz, hz A] at hs
    exact (lt_irrefl _ hs)
  exact compare_orders (by exact_mod_cast (Nat.card_pos (α := H))) (by exact_mod_cast hn)
    (by omega) he hf (hx s hs) (by omega) hw

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Counting involutions in the subgroup

Fix one involution. Any other involution either commutes with it or
is conjugate to it within the subgroup, since their product then has
odd order. In coordinates at the fixed point, the relative normalizer
of the translation subgroup is precisely the upper triangular part.
-/

section

open scoped MatrixGroups Classical
open Matrix Subgroup Finset

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H : Subgroup SL(2,F)} {x y g : SL(2,F)}

theorem involution_alternative (hx : x*x = 1) (hy : y*y = 1) (ha : x ∈ H) (hb : y ∈ H) :
    Commute x y ∨ ∃ w : H, MulAut.conj w.val y = x := by
  by_cases h : (x*y)*(x*y) = 1
  · have e := inv_eq_of_mul_eq_one_right h
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hy, inv_eq_of_mul_eq_one_right hx] at e
    exact Or.inl e.symm
  obtain ⟨k,hk⟩ := odd_order (mt (involution_iff _).mpr h)
  have he : MulAut.conj x (x*y) = (x*y)⁻¹ := by
    rw [MulAut.conj_apply, ← mul_assoc, hx,one_mul,_root_.mul_inv_rev,inv_eq_of_mul_eq_one_right hy]
  have hw : (x*y)^k * x * ((x*y)^k)⁻¹ = y := by
    have hm : (x*y)^k * (x*y)^k = (x*y)⁻¹ := by
      rw [← pow_add, ← two_mul, ← mul_eq_one_iff_eq_inv, ← pow_succ, ← hk, pow_orderOf_eq_one]
    have he' : x * ((x*y)^k)⁻¹ = (x*y)^k * x := by
      have hh := congrArg (fun z => (z ^ k)⁻¹) he
      rw [← map_pow, ← map_inv, MulAut.conj_apply, mul_inv_eq_iff_eq_mul, inv_pow, inv_inv] at hh
      exact hh
    rw [mul_assoc, he', ← mul_assoc, hm, _root_.mul_inv_rev, inv_mul_cancel_right,
      inv_eq_of_mul_eq_one_right hy]
  refine Or.inr ⟨⟨_, H.inv_mem (H.pow_mem (H.mul_mem ha hb) k)⟩,?_⟩
  exact (congrArg (MulAut.conj ((x*y)^k)⁻¹) hw.symm).trans (by rw [MulAut.conj_apply, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])

omit [Fintype F] [CharP F 2] in
theorem borel_of_transport (hx : x ∈ translations F) (hn : x ≠ 1)
    (hy : MulAut.conj g x ∈ translations F) : g ∈ borel F := by
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨d,hd⟩ := hy
  rw [MulAut.conj_apply, eq_comm, mul_inv_eq_iff_eq_mul] at hd
  have he := congrArg (fun z : SL(2,F) => z.val 1 1) hd
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at he
  simp [upper] at he
  have hb : b ≠ 0 := fun h => hn (h ▸ upper_one)
  have hz : g 1 0 = 0 := he.resolve_right hb
  obtain ⟨a,ha⟩ := Odd.upper_of_zero hz
  exact ⟨a,_,ha.symm⟩

omit [Fintype F] [CharP F 2] in
theorem borel_transport (hg : g ∈ borel F) (hx : x ∈ translations F) :
    MulAut.conj g x ∈ translations F := by
  obtain ⟨a,b,rfl⟩ := hg
  obtain ⟨c,rfl⟩ := hx
  rw [MulAut.conj_apply,upper_inv,upper_mul,upper_mul,mul_one,mul_inv_cancel]
  exact ⟨_,rfl⟩

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Involution count from the stabilizer of one point

When H contains an involution, let V be its translation subgroup at
the fixed point and L the stabilizer of that point. Then the number
of involutions is [H:L](|V|−1).
-/

section

open scoped MatrixGroups Classical
open Subgroup Finset

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

private theorem cent_translation {F : Type} [Field F] [CharP F 2] {g : SL(2,F)} (hc : Commute (upper 1 1) g) :
    g = upper 1 (g.val 0 1) := by
  have hh (i : Fin 2) := congrArg (fun z : SL(2,F) => z.val 0 i) hc.eq
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hh
  have h₀ : g.val 1 0 = 0 := by simpa [upper] using hh 0
  have h₁ : g.val 1 1 = g.val 0 0 := by
    have he := hh 1
    simp [upper] at he
    rw [add_comm (g.val 0 0)] at he
    exact add_left_cancel he
  have he := Odd.det_entries g
  rw [h₀,mul_zero,sub_zero,h₁,← sq] at he
  have ha : g.val 0 0 = 1 :=
    (eq_or_eq_neg_of_sq_eq_sq _ (1:F) (by simpa using he)).elim id
      (fun h => h.trans (CharTwo.neg_eq _))
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, h₀, h₁, ha]

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H : Subgroup SL(2,F)} {g x : SL(2,F)}

def pointTranslations (H : Subgroup SL(2,F)) (g : SL(2,F)) :=
  H ⊓ (translations F).comap (MulAut.conj g).toMonoidHom

def pointStabilizer (H : Subgroup SL(2,F)) (g : SL(2,F)) :=
  H ⊓ (borel F).comap (MulAut.conj g).toMonoidHom

omit [Fintype F] [CharP F 2] in
theorem point_le : pointTranslations H g ≤ pointStabilizer H g :=
  fun _ h => ⟨h.1, translations_le_borel h.2⟩

omit [Fintype F] [CharP F 2] in
theorem point_transport {w : SL(2,F)} (hx : x ∈ pointTranslations H g)
    (hn : x ≠ 1) (hw : w ∈ H) :
    MulAut.conj w x ∈ pointTranslations H g ↔ w ∈ pointStabilizer H g := by
  have he : MulAut.conj g (MulAut.conj w x) = MulAut.conj (MulAut.conj g w) (MulAut.conj g x) := by
    rw [MulAut.conj_apply w, map_mul,map_mul,map_inv, MulAut.conj_apply (MulAut.conj g w)]
  have hm : MulAut.conj g x ∈ translations F := hx.2
  have hh : MulAut.conj g x ≠ 1 := fun e => hn ((MulAut.conj g).injective (e.trans (map_one _).symm))
  change (_ ∈ H ∧ MulAut.conj g (MulAut.conj w x) ∈ translations F) ↔
    (w ∈ H ∧ MulAut.conj g w ∈ borel F)
  rw [SemisimpleCentralizer.conj_mem hw, he, and_iff_right (show x ∈ H from hx.1), and_iff_right hw]
  exact ⟨borel_of_transport hm hh,fun h => borel_transport h hm⟩

omit [Fintype F] [CharP F 2] in
theorem point_normalizes : pointStabilizer H g ≤ reducer H (pointTranslations H g) := by
  intro w hw
  refine ⟨hw.1, ((le_normalizer_iff (H := pointStabilizer H g)).mpr ?_) hw⟩
  intro u hu y hy
  by_cases hn : y = 1
  · simp [hn]
  exact (point_transport hy hn hu.1).mpr hu

omit [Fintype F] [CharP F 2] in
theorem point_disjoint : DisjointConjugates H (pointTranslations H g) := by
  intro y hy hn w hw hm
  exact (point_normalizes ((point_transport hy hn hw).mp hm)).2

theorem invSet_bundle (hx : x ∈ H) (hg : MulAut.conj g x = upper 1 1)
    (ht : x*x = 1) : invSet H = bundle H (pointTranslations H g) := by
  ext y
  rw [mem_invSet, mem_bundle]
  apply and_congr_right
  intro hy
  constructor
  · intro hm
    rcases involution_alternative ht hm hx y.prop with hc|⟨w,hw⟩
    · have he := hc.map (MulAut.conj g)
      rw [hg] at he
      refine ⟨1,?_⟩
      rw [Subgroup.coe_one, map_one, MulAut.one_apply]
      exact ⟨y.prop,_,(cent_translation he).symm⟩
    · exact ⟨w,by rw [hw]; exact ⟨hx,1,hg.symm⟩⟩
  · rintro ⟨w,hw⟩
    have hh := involutions.square (MulAut.conj g (MulAut.conj w.val y.val)) hw.2
    apply (MulAut.conj w.val).injective
    apply (MulAut.conj g).injective
    rwa [map_mul,map_mul,map_one,map_one]

theorem point_count (hx : x ∈ H) (hg : MulAut.conj g x = upper 1 1) (hn : x ≠ 1)
    (ht : x*x = 1) :
    Nat.card (pointStabilizer H g) * invCount H + Nat.card H =
      Nat.card H * Nat.card (pointTranslations H g) := by
  have he : pointStabilizer H g = reducer H (pointTranslations H g) := by
    apply le_antisymm point_normalizes
    intro w hw
    have h : x ∈ pointTranslations H g := ⟨hx,1,hg.symm⟩
    exact (point_transport h hn hw.1).mp ((mem_normalizer_iff.mp hw.2 _).mp h)
  have e := bundle_sum (fun _ => 1) (fun _ _ _ => rfl) (show pointTranslations H g ≤ H from
    inf_le_left) point_disjoint
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.card_eq_fintype_card,
    ← he, ← invSet_bundle hx hg ht] at e
  rw [mul_sub,mul_one,eq_sub_iff_add_eq] at e
  exact_mod_cast e

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Centralizers in the point stabilizer

If a subgroup contains a nonsplit torus part, each point stabilizer is
proper. A nontranslation in a stabilizer has a split centralizer contained
there, which embeds into the quotient by the translations.
-/

section

open scoped MatrixGroups Classical
open Subgroup Finset

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] {A V L : Subgroup G}

theorem product_card_le (ha : A ≤ L) (hv : V ≤ L) (hd : ∀ x ∈ A, x ∈ V → x = 1) :
    Nat.card V * Nat.card A ≤ Nat.card L := by
  let i : V × A → L := fun p => ⟨p.1.val * p.2.val, L.mul_mem (hv p.1.prop) (ha p.2.prop)⟩
  have hi : Function.Injective i := by
    rintro ⟨v,a⟩ ⟨w,b⟩ e
    replace e : v.val * a.val = w.val * b.val := congrArg Subtype.val e
    have he : w.val⁻¹ * v.val = b.val * a.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have hn := hd _ (he.symm ▸ A.mul_mem b.prop (A.inv_mem a.prop)) (V.mul_mem (V.inv_mem w.prop) v.prop)
    obtain rfl : w = v := Subtype.ext (inv_mul_eq_one.mp hn)
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective i hi

namespace Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {g x : SL(2,F)}

theorem nonsplit_outside (hc : SemisimpleCentralizer H C) (hn : ¬ IsSplit C) {y : H}
    (hy : y ∈ bundle H C) (g : SL(2,F)) : MulAut.conj g y.val ∉ borel F := by
  intro hh
  obtain ⟨he,w,hw⟩ := mem_bundle.mp hy
  exact hn (hc.split_of_borel hw (fun e => he ((MulAut.conj w.val).injective
    (e.trans (map_one _).symm))) ((isConj_iff.mpr ⟨w.val,rfl⟩).symm.trans
      (isConj_iff.mpr ⟨g,rfl⟩)) hh)

theorem nonsplit_proper (hc : SemisimpleCentralizer H C) (hn : ¬ IsSplit C) (g : SL(2,F)) :
    pointStabilizer H g < H := by
  have hn' : 0 < #(bundle H C) := by
    have := hc.third
    have := Nat.card_pos (α := H)
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hn'
  refine lt_of_le_of_ne (show pointStabilizer H g ≤ H from fun _ hw => hw.1) fun e => ?_
  have he : y.val ∈ pointStabilizer H g := e.symm ▸ y.prop
  exact nonsplit_outside hc hn hy g he.2

omit [Fintype F] in
theorem point_regular (hx : x ∈ pointStabilizer H g) (ht : x ∉ pointTranslations H g) :
    tr x ≠ 0 := by
  rw [← tr_conj g]
  obtain ⟨a,b,he⟩ := (show MulAut.conj g x ∈ borel F from hx.2)
  rw [← he]
  exact upper_regular a (fun h => ht ⟨hx.1,b,by rw [← h]; exact he⟩) b

theorem TwoTori.point_lower (h : TwoTori H C D) (hc : SemisimpleCentralizer H C)
    (hn : ¬ IsSplit C) (hd : SemisimpleCentralizer H D)
    (hx : x ∈ pointStabilizer H g) (ht : x ∉ pointTranslations H g) :
    Nat.card (pointTranslations H g) * Nat.card D ≤ Nat.card (pointStabilizer H g) := by
  have hr := point_regular hx ht
  let y : H := ⟨x,hx.1⟩
  have hy : y ∈ regularSet H := mem_regularSet.mpr hr
  rw [h.cover,mem_union] at hy
  have hs := hd.card_at (hy.resolve_left (fun e => nonsplit_outside hc hn e g hx.2))
  rw [hs]
  refine product_card_le ?_ point_le ?_
  · intro a ha
    refine ⟨ha.1,?_⟩
    exact cent_borel (show MulAut.conj g x ∈ borel F from hx.2)
      (by rw [tr_conj]; exact hr) (mem_cent.mpr ((mem_cent.mp ha.2).map (MulAut.conj g)))
  · intro a ha hv
    by_contra he
    have hz := tr_ne_of_comm hr (mem_cent.mp ha.2) he
    apply hz
    rw [← tr_conj g, tr_zero]
    exact involutions.square _ hv.2

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Comparing the two torus orders in the mixed case

The orbit of the fixed point of an involution has more than one
element. Counting involutions in this orbit forces the split part
to have smaller order than the nonsplit part.
-/

section

open scoped MatrixGroups Classical
open Finset Subgroup

namespace TruthMines.ZetaMultiplicity.Split

private theorem point_inequality {h j l v d : ℕ} (hj : 2*j < h) (hl : l < h)
    (hv : v ≤ l) (hc : l*j + h = h*v) (hm : 1 < v) (hd : 0 < d)
    (he : v < l → v*d ≤ l) : (1+j)*d < h := by
  have hh : v < l := by
    refine lt_of_le_of_ne hv fun e => ?_
    subst l
    have := Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < v)
    have := Nat.mul_le_mul_right h hm
    nlinarith
  have hu : (1+j)*l < h*v := by nlinarith
  have ht := Nat.mul_lt_mul_of_pos_right hu hd
  have hs := Nat.mul_le_mul_left h (he hh)
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  nlinarith

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

private theorem exists_involution (h : 2 ∣ Nat.card H) :
    ∃ x ∈ H, x ≠ 1 ∧ x*x = 1 ∧ ∃ g, MulAut.conj g x = upper 1 1 := by
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := H) 2 h
  have hn : x.val ≠ 1 := fun e => by
    have : x = (1:H) := Subtype.ext e
    simp [this] at hx
  have ht : x.val*x.val = 1 := congrArg Subtype.val
    (show x*x = 1 by simpa only [hx,sq] using pow_orderOf_eq_one x)
  exact ⟨_,x.prop,hn,ht,isConj_iff.mp (single hn ht).symm⟩

private theorem TwoTori.point_bound (h : TwoTori H C D) (hc : SemisimpleCentralizer H C)
    (hn : ¬ IsSplit C) (hd : SemisimpleCentralizer H D) (hs : IsSplit D) :
    (1+invCount H)*Nat.card D < Nat.card H := by
  have h₁ : C ≠ ⊥ := fun e => hn (e.symm ▸ split_bot)
  have h₂ : D ≠ ⊥ := by
    intro e
    have := hd.card_ge
    rw [e,Subgroup.card_bot] at this
    omega
  obtain ⟨x,hx,he,ht,g,hg⟩ := exists_involution (h.even (fun e => hn (e.symm ▸ hs)) h₁ h₂)
  have hj : 2 * invCount H < Nat.card H := by
    have ha := hc.third
    have hb := hd.third
    have hh := partition_size H
    rw [h.cover,card_union_of_disjoint (hc.separate_split hn hs)] at hh
    omega
  have hv : 1 < Nat.card (pointTranslations H g) := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]
    exact ⟨⟨⟨x,hx,1,hg.symm⟩,1,fun e => he (congrArg Subtype.val e)⟩⟩
  have hle : pointTranslations H g ≤ pointStabilizer H g := point_le
  have hv' : Nat.card (pointTranslations H g) ≤ Nat.card (pointStabilizer H g) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
  refine point_inequality hj (Subgroup.card_lt_of_lt (nonsplit_proper hc hn g)) hv'
    (point_count hx hg he ht) hv Nat.card_pos ?_
  intro hlt
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ pointStabilizer H g ≤ pointTranslations H g
    from fun e => hlt.ne (congrArg (fun S : Subgroup SL(2,F) => Nat.card S) (le_antisymm hle e)))
  exact h.point_lower hc hn hd hy hy'

theorem TwoTori.mixed_sizes (h : TwoTori H C D) (hn : ¬ IsSplit C) (hs : IsSplit D) :
    Nat.card D < Nat.card C := by
  have hc := h.left.resolve_left (fun e => hn (e.symm ▸ split_bot))
  rcases h.right with e|hd
  · rw [e,Subgroup.card_bot]
    have := hc.card_ge
    omega
  have he : (1 + (invCount H : ℝ)) * Nat.card D < (Nat.card H : ℝ) :=
    by exact_mod_cast h.point_bound hc hn hd hs
  have hp : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have ht : (0 : ℝ) < Nat.card D := by exact_mod_cast Nat.card_pos
  by_contra! hle
  have hk : (1 : ℝ) / Nat.card D ≤ (1 : ℝ) / Nat.card C :=
    one_div_le_one_div_of_le hp (by exact_mod_cast hle)
  have ha := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ Nat.card H by positivity)
  have hb : (1 + (invCount H : ℝ)) < Nat.card H * (1 / (Nat.card D : ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    exact (lt_div_iff₀ ht).mpr he
  linarith only [ha,hb,h.size]

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Full constituent multiplicities with two split parts

If the sum of the two affine multiplicities exceeds two, parity
forces both to be two. Their generated subgroup still fixes a plane,
so it is properly contained in the Borel. The corresponding relative
zeta orders give the second detector.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

private theorem reflected_borel {F : Type} [Field F] [CharP F 2] : Reflected (borel F) := by
  intro g
  by_cases hc : g.val 1 0 = 0
  · obtain ⟨a,ha⟩ := Odd.upper_of_zero hc
    exact ⟨g⁻¹,(borel F).inv_mem ⟨a,_,ha.symm⟩,by simp⟩
  let t := (g.val 0 0 + g.val 1 1) / g.val 1 0
  refine ⟨upper 1 t,⟨1,t,rfl⟩,(involution_iff _).mpr ?_⟩
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [upper,t,mul_div_cancel₀ _ hc,add_assoc,CharTwo.add_self_eq_zero]

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C D : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem TwoTori.split_certificate (h : TwoTori H C D) (hc : IsSplit C) (hd : IsSplit D)
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hn : 2 ≤ (cosetRep H).mult i) :
    0 < certifiedDensity (subfield ρ H) ((cosetRep H).mult i) := by
  obtain ⟨K,hk⟩ := hc.affine
  obtain ⟨J,hj⟩ := hd.affine
  by_cases he : (cosetRep K).mult i + (cosetRep J).mult i ≤ 2
  · apply split_detection ρ hρ h hk hj hn hk.upper hj.upper le_rfl borel_lt_top
    intro s hs
    have := multiplicity_nonneg (subfield ρ ⊤) s
    omega
  have ha := coset_antitone hk.lower i
  have hb := coset_antitone hj.lower i
  have hu := translation_mult i
  have h₁ := affine_parity (ClassAverages.cosets i).respects hk.lower hk.upper
  have h₂ := affine_parity (ClassAverages.cosets i).respects hj.lower hj.upper
  have hg := coset_span i hk.lower hj.lower (by omega) (by omega)
  have hl : K ⊔ J < borel F := by
    refine lt_of_le_of_ne (sup_le hk.upper hj.upper) fun e => ?_
    rw [e] at hg
    have := reflected_borel.mult i
    omega
  apply split_detection ρ hρ h hk hj hn le_sup_left le_sup_right hl.le hl
  intro s hs
  have hp := affine_parity (ClassAverages.orders ρ hρ s).respects
    (hk.lower.trans le_sup_left) hl.le
  have := multiplicity_nonneg (subfield ρ (borel F)) s
  omega

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Self-pairings on the two ambient tori

The sum of the two self-pairings is determined by the dimension
and the trace of an involution. Both are known in terms of the
dimension of the translation invariants.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

theorem coset_trace (H : Subgroup G) [Fintype H] (i : Irr ℂ G) :
    ∑ x : H, i.rep.character x.val = (Nat.card H:ℂ) * (cosetRep H).mult i := by
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have he := (i.rep.restrict H).ρ.card_inv_mul_sum_char_eq_finrank
  have hh := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) he
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hh
  rw [mult, Artin.pair_comm, cosetRep, pair_perm]
  exact hh

def pairTrace (A : Artin ℂ G) (g : G) : ℝ :=
  (A.character g * A.character g⁻¹).re

omit [DiscreteTopology G] in
theorem pairTrace_mean (A : Artin ℂ G) :
    (∑ g : G, pairTrace A g) = (Nat.card G : ℝ) * A.pair A := by
  have h := A.pair_eq_sum A
  replace h := congrArg (fun z : ℂ => (Nat.card G : ℂ) * z) h
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
  simpa only [pairTrace, Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using congrArg Complex.re h.symm

omit [DiscreteTopology G] in
theorem pairTrace_restrict (A : Artin ℂ G) (K : Subgroup G) :
    classMean (pairTrace A) K = ((A.restrict K).pair (A.restrict K) : ℝ) := by
  rw [classMean, div_eq_iff (by exact_mod_cast (Nat.card_pos (α := K)).ne'), mul_comm]
  exact pairTrace_mean (A.restrict K)

omit [DiscreteTopology G] in
theorem pairTrace_irred (i : Irr ℂ G) : classMean (pairTrace i.rep) ⊤ = 1 := by
  rw [classMean, ← (Subgroup.topEquiv (G := G)).symm.toEquiv.sum_comp, Subgroup.card_top]
  change (∑ g : G, pairTrace i.rep g) / (Nat.card G : ℝ) = 1
  rw [pairTrace_mean, i.irred.pair_self, Nat.cast_one, mul_one,
    div_self (by exact_mod_cast (Nat.card_pos (α := G)).ne')]

namespace Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H N : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem translation_trace (hn : 2 ≤ (cosetRep H).mult i) :
    i.rep.character (upper 1 1) = ((cosetRep (translations F)).mult i : ℂ) - 1 := by
  let U := translations F
  have he := coset_trace U i
  have hs : ∑ x ∈ univ.erase (1 : U), i.rep.character x.val =
      (Nat.card (torus F) : ℂ) * i.rep.character (upper 1 1) := by
    have hc : #(univ.erase (1 : U)) = Nat.card (torus F) := by
      rw [card_erase_of_mem (mem_univ _),card_univ, ← Nat.card_eq_fintype_card,
        card_translations,card_torus,Fintype.card_units]
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have h : x.val ≠ 1 := fun e => (mem_erase.mp hx).1 (Subtype.ext e)
    obtain ⟨g,hg⟩ := isConj_iff.mp (single h (involutions.square _ x.prop))
    rw [← hg,i.rep.character_conj]
  rw [← add_sum_erase _ _ (mem_univ (1 : U)),hs,Subgroup.coe_one,character_one,
    repeated_degree hn,show Nat.card U = _ from card_translations F,card_field,
    card_torus] at he
  push_cast at he
  apply mul_left_cancel₀ (show (Fintype.card Fˣ : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr
    Fintype.card_pos.ne')
  change _ = _ * (((cosetRep U).mult i : ℂ) - 1)
  linear_combination he

theorem pairTrace_translation (hn : 2 ≤ (cosetRep H).mult i) :
    pairTrace i.rep (upper 1 1) = (((cosetRep (translations F)).mult i : ℝ) - 1)^2 := by
  have he : (upper (1 : Fˣ) 1)⁻¹ = upper 1 1 :=
    inv_eq_of_mul_eq_one_right ((involution_iff _).mpr rfl)
  rw [pairTrace, he, translation_trace hn]
  simp [sq]

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Multiplicity-free restriction to the nonsplit torus

The split torus already requires at least d + 2a of the combined
self-pairing 2d + 2a. This leaves exactly d on the other torus.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C N : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem TwoTori.self_pairing (h : TwoTori ⊤ N (torus F)) (hn : 2 ≤ (cosetRep H).mult i) :
    (i.rep.restrict N).pair (i.rep.restrict N) +
      (i.rep.restrict (torus F)).pair (i.rep.restrict (torus F)) =
        2 * (i.rep.dim + (cosetRep (translations F)).mult i) := by
  have he := h.mean (pairTrace i.rep) (by
    intro x y he
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    rw [pairTrace,pairTrace,← hg, ← MulAut.conj_apply, ← map_inv,
      MulAut.conj_apply,MulAut.conj_apply,character_conj,character_conj])
  have ho : pairTrace i.rep 1 = (i.rep.dim : ℝ)^2 := by simp [pairTrace,character_one,sq]
  have hj : (invCount (⊤ : Subgroup SL(2,F)) : ℝ) =
      (Fintype.card F : ℝ)^2 - 1 := by linarith [invCount_top_real F]
  rw [pairTrace_irred, pairTrace_restrict, pairTrace_restrict, card_top_real,
    pairTrace_translation hn, ho, hj, repeated_degree hn, card_torus] at he
  rw [repeated_degree hn,card_torus]
  have hq : (Fintype.card F : ℝ) = Fintype.card Fˣ + (1 : ℝ) := by exact_mod_cast card_field F
  push_cast at he
  rw [hq] at he
  apply Nat.cast_injective (R := ℝ)
  push_cast
  apply mul_left_cancel₀ (show ((Fintype.card Fˣ : ℝ) + 1) * Fintype.card Fˣ *
    (Fintype.card Fˣ + (2 : ℝ)) ≠ 0 by positivity)
  linear_combination -he

theorem nonsplit_bound (hq : 2 < Fintype.card F) (h : TorusPart H C)
    (hs : ¬IsSplit C) (hn : 2 ≤ (cosetRep H).mult i) :
    Nat.card C * (cosetRep C).mult i ≤ Fintype.card F + 1 := by
  obtain ⟨N,hle,hN,hp⟩ := nonsplit_extension hq h hs
  have : IsMulCommutative N := hN.abelian
  have : IsMulCommutative (torus F) := (diagonal_part hq).abelian
  have he := hp.self_pairing hn
  have ht := (abelian_pair (i.rep.restrict (torus F))).2
  rw [dim_restrict] at ht
  have hd := repeated_degree hn
  rw [← hp.card_other]
  exact restriction_bound hle i (by omega)

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Multiplicities when a torus does not split

The strict inequality between the torus orders in the mixed case,
or the existence of regular elements in the purely nonsplit case,
gives the strict inequality needed by the fixed-field density bound.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

private theorem slot_bound {h j c d x y q n : ℝ} (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (hj : 1 + j < h) (hs : h * (1/c + 1/d) = 2 * (1+j))
    (he : 2*h*n = h*(x+y) - 2*j*q) (hx : c*x ≤ q+1)
    (hy : d*y ≤ q+1 ∨ d < c ∧ d*(y-2) ≤ q-1) :
    (n-1)*h < q := by
  have ha : x ≤ (q+1) * (1/c) := by
    rw [mul_one_div,le_div_iff₀ hc,mul_comm]
    exact hx
  rcases hy with hy|⟨hlt,hy⟩
  · have hb : y ≤ (q+1) * (1/d) := by
      rw [mul_one_div,le_div_iff₀ hd,mul_comm]
      exact hy
    have hu := mul_le_mul_of_nonneg_left (add_le_add ha hb) hh.le
    have ht := congrArg (fun a : ℝ => (q+1)*a) hs
    linarith only [hu,ht,he,hj]
  · have hb : y-2 ≤ (q-1) * (1/d) := by
      rw [mul_one_div,le_div_iff₀ hd,mul_comm]
      exact hy
    have hu := mul_le_mul_of_nonneg_left (add_le_add ha hb) hh.le
    have ht := congrArg (fun a : ℝ => q*a) hs
    have hv := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hd hlt) hh
    linarith only [hu,ht,he,hv]

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C D : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem TwoTori.nonsplit_size (hq : 2 < Fintype.card F) (h : TwoTori H C D)
    (hc : ¬ IsSplit C) (hn : 2 ≤ (cosetRep H).mult i) :
    ((cosetRep H).mult i - 1) * Nat.card H < Fintype.card F := by
  have ha := h.left.resolve_left (fun e => hc (e.symm ▸ split_bot))
  have hj : 1 + invCount H < Nat.card H := by
    have := partition_size H
    have := ha.third
    have := Finset.card_le_card ha.subset
    omega
  have he := h.balance (ClassAverages.cosets i) (w := 1) (by
    rw [regular_mult, repeated_degree hn]
    omega)
  rw [mul_one] at he
  have hm : (((cosetRep H).mult i : ℝ)-1) * Nat.card H < Fintype.card F := by
    refine slot_bound (x := (cosetRep C).mult i) (y := (cosetRep D).mult i)
      (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
      (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hj) h.size (by exact_mod_cast he)
      (by exact_mod_cast nonsplit_bound hq h.left hc hn) ?_
    by_cases hd : IsSplit D
    · refine Or.inr ⟨by exact_mod_cast h.mixed_sizes hc hd, ?_⟩
      obtain ⟨K,hk⟩ := hd.affine
      have hu := (coset_antitone hk.lower i).trans (translation_mult i)
      have hr := hk.relation _ (ClassAverages.cosets i)
      rw [regular_mult, repeated_degree hn, card_torus] at hr
      have hw : (Nat.card D : ℝ) *
          (((cosetRep D).mult i : ℝ) - (cosetRep K).mult i) = Fintype.card Fˣ := by
        have : (Nat.card D : ℤ) * (((cosetRep D).mult i : ℤ) - (cosetRep K).mult i) =
            Fintype.card Fˣ := by omega
        exact_mod_cast this
      have hq' : (Fintype.card F : ℝ) = Fintype.card Fˣ + (1 : ℝ) := by exact_mod_cast card_field F
      have hb : ((cosetRep K).mult i : ℝ) ≤ 2 := by exact_mod_cast hu
      linarith only [hw,hq',mul_le_mul_of_nonneg_left hb
        (show (0 : ℝ) ≤ Nat.card D by positivity)]
    · exact Or.inl (by exact_mod_cast nonsplit_bound hq h.right hd hn)
  have hc' : ((((cosetRep H).mult i - 1 : ℕ) : ℝ)) * Nat.card H < Fintype.card F := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    exact hm
  exact_mod_cast hc'

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Zeros of the full constituent multiplicity

For every intermediate field of an extension with group SL₂ in
characteristic two, each irreducible multiplicity in its permutation
representation gives a lower bound for the orders of a positive
proportion of its zeta zeros, counted with multiplicity.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

theorem small_threshold (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : n ≤ 1) :
    0 < certifiedDensity K n := by
  have hp : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine lt_of_lt_of_le ?_ ((HasMass.zeta K).certify K Nat.one_pos ?_)
  · positivity
  intro z
  have := multiplicity_nonneg K z
  rw [large,Nat.cast_one,one_mul]
  split <;> omega

namespace Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

omit [CharP F 2] in
private theorem small_degree (hq : Fintype.card F ≤ 2) (i : Irr ℂ SL(2,F)) : i.rep.dim ≤ 2 := by
  let := Fintype.ofFinite (Irr ℂ SL(2,F))
  have hs : (∑ j : Irr ℂ SL(2,F), j.rep.dim * j.rep.dim) = Nat.card SL(2,F) := by
    have := dim_decomp (cosetRep (⊥ : Subgroup SL(2,F))) _ (Finset.subset_univ _)
    simpa only [regular_mult,cosetRep,dim_perm,Subgroup.index_bot] using this.symm
  have ht := Finset.single_le_sum (f := fun j : Irr ℂ SL(2,F) => j.rep.dim * j.rep.dim)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hs,card_SL₂,show Fintype.card F = 2 from le_antisymm hq Fintype.one_lt_card] at ht
  nlinarith

omit [CharP F 2] in
private theorem small_stabilizer (hq : Fintype.card F ≤ 2) (H : Subgroup SL(2,F))
    (i : Irr ℂ SL(2,F)) (hn : 2 ≤ (cosetRep H).mult i) : Nat.card H < Fintype.card F := by
  have h := coset_antitone (show ⊥ ≤ H from bot_le) i
  rw [regular_mult] at h
  let := Fintype.ofFinite (Irr ℂ SL(2,F))
  have hs := dim_decomp (cosetRep H) _ (Finset.subset_univ _)
  have ht := Finset.single_le_sum (f := fun j : Irr ℂ SL(2,F) => (cosetRep H).mult j * j.rep.dim)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← hs,cosetRep,dim_perm] at ht
  have hl : 4 ≤ H.index := (Nat.mul_le_mul hn (hn.trans h)).trans ht
  have hh := Nat.mul_le_mul_left (Nat.card H) hl
  rw [H.card_mul_index,card_SL₂,show Fintype.card F = 2 from
    le_antisymm hq Fintype.one_lt_card] at hh
  have := Fintype.one_lt_card (α := F)
  omega

/-- Full multiplicity, for every stabilizer and every irreducible. -/
theorem constituent_certificate (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F)) :
    0 < certifiedDensity (subfield ρ H) ((cosetRep H).mult i) := by
  by_cases hn : 2 ≤ (cosetRep H).mult i
  · by_cases hq : 2 < Fintype.card F
    · obtain ⟨C,D,h⟩ := twoTori H
      by_cases hc : IsSplit C
      · by_cases hd : IsSplit D
        · exact h.split_certificate hc hd ρ hρ hn
        · have hs := h.symm.nonsplit_size hq hd hn
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ (cosetRep H).mult i)] using
            fixed_positive_certificate ρ hρ (by omega) hs
      · have hs := h.nonsplit_size hq hc hn
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ (cosetRep H).mult i)] using
          fixed_positive_certificate ρ hρ (by omega) hs
    · have hle := coset_antitone (show ⊥ ≤ H from bot_le) i
      rw [regular_mult] at hle
      have := small_degree (le_of_not_gt hq) i
      rw [show (cosetRep H).mult i = 2 by omega]
      exact fixed_positive_certificate ρ hρ (n := 1) Nat.one_pos
        (by simpa using small_stabilizer (le_of_not_gt hq) H i hn)
  · exact small_threshold _ (by omega)

theorem constituent_density (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F)) :
    0 < liminf (proportion (subfield ρ H) ((cosetRep H).mult i)) atTop :=
  (constituent_certificate ρ hρ H i).trans_le (certified_le _ _)

end Split
end TruthMines.ZetaMultiplicity

end
