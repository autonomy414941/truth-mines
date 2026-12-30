module

public import TruthMines.Results.ZetaMultiplicity.EvenCharacters
import all TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.LinearCore
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Two-Tori Decomposition for Subgroups of SL₂(2^f)

Semisimple centralizers and orbits, two-tori formulas, torus means, Borel characters, abelian orders, and class averages.
-/

@[expose] public noncomputable section
/-!
## BorelCharacters
-/

section

/-! # The dual group and the diagonal quotient of the Borel -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

open Heilbronn

namespace Heilbronn

variable {X : Type} [CommGroup X] [Finite X]

theorem card_dual : Nat.card (Dual X) = Nat.card X :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity X qbar

noncomputable scoped instance dualFintype (X : Type) [CommGroup X] [Finite X] :
    Fintype (Dual X) := by
  let := Fintype.ofFinite X
  exact Fintype.ofEquiv X
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity X qbar).some.symm.toEquiv

end Heilbronn

namespace Split

variable {F : Type} [Field F]

private theorem diagonal_upper (g : borel F) {a : Fˣ} {b : F} (h : upper a b = g.val) :
    g.property.choose = a := by
  obtain ⟨c, hc⟩ := g.property.choose_spec
  exact (upper_inj (hc.trans h.symm)).1

def projection (F : Type) [Field F] : borel F →* Fˣ where
  toFun g := g.property.choose
  map_one' := by exact diagonal_upper 1 upper_one
  map_mul' := by
    rintro ⟨_, a, b, rfl⟩ ⟨_, c, d, rfl⟩
    rw [diagonal_upper ⟨upper a b,a,b,rfl⟩ (a := a) (b := b) rfl,
      diagonal_upper ⟨upper c d,c,d,rfl⟩ (a := c) (b := d) rfl]
    exact diagonal_upper _ (upper_mul a c b d).symm

theorem projection_upper (a : Fˣ) (b : F) :
    projection F ⟨upper a b, a, b, rfl⟩ = a :=
  by exact diagonal_upper _ (b := b) rfl

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Centralizers of semisimple elements in subgroups of SL₂

The trace distinguishes the elements of such a centralizer up to inversion.
This bounds the relative normalizer and makes the conjugate sums disjoint.
-/

section

open scoped MatrixGroups Classical
open Subgroup

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {x : SL(2,F)}

def SemisimpleCentralizer (H C : Subgroup SL(2,F)) : Prop :=
  ∃ x ∈ H, tr x ≠ 0 ∧ C = H ⊓ cent x

omit [Fintype F] in
theorem ne_one_of_tr (hx : tr x ≠ 0) : x ≠ 1 :=
  fun e => hx ((tr_zero x).mpr (by simp [e]))

namespace SemisimpleCentralizer

omit [Fintype F] [CharP F 2] in
theorem le (h : SemisimpleCentralizer H C) : C ≤ H := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact inf_le_left

theorem regular (h : SemisimpleCentralizer H C) (hx : x ∈ C) (hn : x ≠ 1) :
    tr x ≠ 0 := by
  obtain ⟨_,_,hy,rfl⟩ := h
  exact tr_ne_of_comm hy (mem_cent.mp hx.2) hn

theorem eq (h : SemisimpleCentralizer H C) (hx : x ∈ C) (hn : x ≠ 1) :
    C = H ⊓ cent x := by
  obtain ⟨_,_,hy,rfl⟩ := h
  have hc := mem_cent.mp hx.2
  have ht := tr_ne_of_comm hy hc hn
  ext y
  simp only [mem_inf, mem_cent]
  exact and_congr_right fun _ =>
    ⟨comm_trans hy hc, comm_trans ht hc.symm⟩

omit [Fintype F] [CharP F 2] in
theorem commute_map {x y g : SL(2,F)} :
    Commute (MulAut.conj g x) (MulAut.conj g y) ↔ Commute x y :=
  ⟨fun h => (MulAut.conj g).injective (by rw [map_mul, map_mul, h.eq]),
    fun h => h.map _⟩

omit [Fintype F] [CharP F 2] in
theorem conj_mem {x g : SL(2,F)} (hg : g ∈ H) : MulAut.conj g x ∈ H ↔ x ∈ H := by
  exact (mem_normalizer_iff.mp (le_normalizer hg) x).symm

theorem transport (h : SemisimpleCentralizer H C) {g : SL(2,F)} (hg : g ∈ H)
    (hx : x ≠ 1) (hm : MulAut.conj g x ∈ C) (y : SL(2,F)) :
    MulAut.conj g y ∈ C ↔ y ∈ H ⊓ cent x := by
  have he := h.eq hm (fun e => hx ((MulAut.conj g).injective (e.trans (map_one _).symm)))
  rw [he, mem_inf, mem_inf, mem_cent, mem_cent, commute_map, conj_mem hg]

theorem disjoint (h : SemisimpleCentralizer H C) : DisjointConjugates H C := by
  intro x hx hn g hg hm
  refine mem_normalizer_iff.mpr fun y => ?_
  exact (show y ∈ C ↔ y ∈ H ⊓ cent x by rw [h.eq hx hn]).trans (h.transport hg hn hm y).symm

theorem card_ge (h : SemisimpleCentralizer H C) : 3 ≤ Nat.card C := by
  have ho : ¬2 ∣ Nat.card C := odd_size (fun _ => h.regular)
  obtain ⟨x,hx,ht,rfl⟩ := h
  let c : ↥(H ⊓ cent x) := ⟨x,hx,mem_cent.mpr (Commute.refl _)⟩
  have hn : c ≠ 1 := fun e => ne_one_of_tr ht (congrArg Subtype.val e)
  have := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial ↥(H ⊓ cent x) from
    ⟨c,1,hn⟩)
  rw [← Nat.card_eq_fintype_card] at this
  omega

theorem reducer_card (h : SemisimpleCentralizer H C) :
    Nat.card (reducer H C) = Nat.card C ∨ Nat.card (reducer H C) = 2 * Nat.card C := by
  have hl : C ≤ reducer H C := le_inf h.le le_normalizer
  by_cases he : reducer H C ≤ C
  · exact Or.inl (congrArg (fun S : Subgroup SL(2,F) => Nat.card S) (le_antisymm he hl))
  obtain ⟨w, hw, hn⟩ := Set.not_subset.mp he
  obtain ⟨x,hx,ht,rfl⟩ := h
  let C := H ⊓ cent x
  change C ≤ reducer H C at hl
  change ¬reducer H C ≤ C at he
  change Nat.card (reducer H C) = Nat.card C ∨ Nat.card (reducer H C) = 2 * Nat.card C
  have hi {g : SL(2,F)} (hg : g ∈ reducer H C) (hn : g ∉ C) :
      MulAut.conj g x = x⁻¹ := by
    have hm : MulAut.conj g x ∈ C :=
      (mem_normalizer_iff.mp hg.2 x).mp ⟨hx, mem_cent.mpr (Commute.refl _)⟩
    refine (tr_eq_of_comm ht (mem_cent.mp hm.2) (tr_conj _ _)).resolve_left ?_
    intro e
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at e
    exact hn ⟨hg.1, mem_cent.mpr e.symm⟩
  have hd : Nat.card (reducer H C) ≤ 2 * Nat.card C := by
    let i : Bool × C → reducer H C := fun a =>
      (if a.1 then (⟨w, hw⟩ : reducer H C) else 1) * ⟨a.2.val, hl a.2.prop⟩
    have hs : Function.Surjective i := by
      intro g
      by_cases hg : g.val ∈ C
      · exact ⟨(false,⟨g.val,hg⟩), Subtype.ext (by simp [i])⟩
      have hm : w⁻¹ * g.val ∈ C := by
        have he : MulAut.conj (w⁻¹*g.val) x = x := by
          rw [map_mul, MulAut.mul_apply, hi g.prop hg, ← hi hw hn, ← MulAut.mul_apply,
            ← map_mul, inv_mul_cancel, map_one]
          rfl
        rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
        exact ⟨H.mul_mem (H.inv_mem hw.1) g.prop.1, mem_cent.mpr he.symm⟩
      exact ⟨(true,⟨_,hm⟩), Subtype.ext (by simp [i])⟩
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective i hs
  have ht' : Nat.card C < Nat.card (reducer H C) :=
    lt_of_not_ge (fun e =>
      he (Subgroup.eq_of_le_of_card_ge hl e).ge)
  obtain ⟨a,ha⟩ := Subgroup.card_dvd_of_le hl
  have h2 : a ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (Nat.card C) (show 3 ≤ a from h)
    omega
  have heq : a = 2 := by
    by_contra hn
    have := Nat.mul_le_mul_left (Nat.card C) (show a ≤ 1 by omega)
    omega
  exact Or.inr (by rw [ha, heq, Nat.mul_comm])

end SemisimpleCentralizer

end TruthMines.ZetaMultiplicity.Split

end

/-!
## At most two conjugacy classes of semisimple centralizers

Each class accounts for at least one third of the whole subgroup.
A self-normalizing centralizer accounts for at least two thirds.
-/

section

open scoped MatrixGroups Classical
open Finset Subgroup

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

def regularSet (H : Subgroup SL(2,F)) : Finset H :=
  univ.filter fun y : H => tr y.val ≠ 0

omit [CharP F 2] in
theorem mem_regularSet {x : H} : x ∈ regularSet H ↔ tr x.val ≠ 0 := by
  simp [regularSet]

theorem regularSet_lt (H : Subgroup SL(2,F)) : #(regularSet H) < Nat.card H := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  exact card_lt_card ⟨subset_univ _, fun h =>
    ne_one_of_tr (mem_regularSet.mp (h (mem_univ (1 : H)))) rfl⟩

namespace SemisimpleCentralizer

theorem subset (h : SemisimpleCentralizer H C) : bundle H C ⊆ regularSet H := by
  intro y hy
  obtain ⟨hn,w,hh⟩ := mem_bundle.mp hy
  have ht := h.regular hh (fun e => hn ((MulAut.conj w.val).injective (e.trans (map_one _).symm)))
  rwa [mem_regularSet, ← tr_conj w.val]

theorem self {x : H} (hx : x ∈ regularSet H) :
    x ∈ bundle H (H ⊓ cent x.val) :=
  mem_bundle.mpr ⟨ne_one_of_tr (mem_regularSet.mp hx), 1, by
    simp [mem_cent, Commute.refl, x.prop]⟩

theorem at_element (h : SemisimpleCentralizer H C) {x : H} (hx : x ∈ bundle H C) :
    ∃ g : H, ∀ y, MulAut.conj g.val y ∈ C ↔ y ∈ H ⊓ cent x.val := by
  obtain ⟨hn,g,hg⟩ := mem_bundle.mp hx
  exact ⟨g,h.transport g.prop hn hg⟩

theorem card_at (h : SemisimpleCentralizer H C) {x : H} (hx : x ∈ bundle H C) :
    Nat.card C = Nat.card ↥(H ⊓ cent x.val) := by
  obtain ⟨g,hg⟩ := h.at_element hx
  have he : H ⊓ cent x.val = C.comap (MulAut.conj g.val).toMonoidHom :=
    Subgroup.ext fun y => (hg y).symm
  let f := (MulAut.conj g.val).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj g.val).injective
  have hs : Function.Surjective f := (MulAut.conj g.val).surjective
  rw [he, ← card_map_of_injective (K := C.comap f) hf, map_comap_eq_self_of_surjective hs]

theorem bundle_at (h : SemisimpleCentralizer H C) {x : H} (hx : x ∈ bundle H C) :
    bundle H C = bundle H (H ⊓ cent x.val) := by
  obtain ⟨g,hg⟩ := h.at_element hx
  ext y
  rw [mem_bundle, mem_bundle]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨g⁻¹*w, (hg _).mp ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using hw
  · rintro ⟨w,hw⟩
    exact ⟨g*w, by rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply]; exact (hg _).mpr hw⟩

theorem separate (h : SemisimpleCentralizer H C) (k : SemisimpleCentralizer H D)
    (hne : bundle H C ≠ bundle H D) : Disjoint (bundle H C) (bundle H D) :=
  Finset.disjoint_left.mpr fun _ hx hy => hne ((h.bundle_at hx).trans (k.bundle_at hy).symm)

theorem count (h : SemisimpleCentralizer H C) :
    Nat.card (reducer H C) * #(bundle H C) + Nat.card H = Nat.card H * Nat.card C := by
  have he := bundle_sum (fun _ => 1) (fun _ _ _ => rfl) h.le h.disjoint
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.card_eq_fintype_card] at he
  rw [mul_sub, mul_one, eq_sub_iff_add_eq] at he
  exact_mod_cast he

theorem third (h : SemisimpleCentralizer H C) :
    Nat.card H ≤ 3 * #(bundle H C) := by
  have hh := h.count
  have hl := h.card_ge
  have he : Nat.card (reducer H C) * #(bundle H C) ≤
      2 * Nat.card C * #(bundle H C) :=
    Nat.mul_le_mul_right _ (by rcases h.reducer_card with e|e <;> omega)
  by_contra! hne
  have h1 := Nat.mul_lt_mul_of_pos_right hne (show 0 < Nat.card C by omega)
  have h2 := Nat.mul_le_mul_left (Nat.card H) hl
  nlinarith

theorem two_thirds (h : SemisimpleCentralizer H C)
    (he : Nat.card (reducer H C) = Nat.card C) :
    2 * Nat.card H ≤ 3 * #(bundle H C) := by
  have hh := h.count
  rw [he] at hh
  have hl := h.card_ge
  by_contra! hne
  have h1 := Nat.mul_lt_mul_of_pos_right hne (show 0 < Nat.card C by omega)
  have h2 := Nat.mul_le_mul_left (Nat.card H) hl
  nlinarith

theorem double_of_two (h : SemisimpleCentralizer H C) (k : SemisimpleCentralizer H D)
    (hs : Disjoint (bundle H C) (bundle H D)) :
    Nat.card (reducer H C) = 2 * Nat.card C := by
  refine h.reducer_card.resolve_left fun he => ?_
  have hb := lt_of_le_of_lt (card_le_card (union_subset h.subset k.subset)) (regularSet_lt H)
  rw [card_union_of_disjoint hs] at hb
  have := h.two_thirds he
  have := k.third
  omega

theorem cover_of_two (h : SemisimpleCentralizer H C) (k : SemisimpleCentralizer H D)
    (hs : Disjoint (bundle H C) (bundle H D)) :
    regularSet H = bundle H C ∪ bundle H D := by
  apply Subset.antisymm _ (union_subset h.subset k.subset)
  intro x hx
  by_contra hm
  let A := H ⊓ cent x.val
  have ha : SemisimpleCentralizer H A := ⟨x.val,x.prop,mem_regularSet.mp hx,rfl⟩
  have hxa : x ∈ bundle H A := self hx
  have hc := ha.separate h (fun e => hm (mem_union_left _ (e ▸ hxa)))
  have hd := ha.separate k (fun e => hm (mem_union_right _ (e ▸ hxa)))
  have hb := lt_of_le_of_lt (card_le_card (union_subset ha.subset
    (union_subset h.subset k.subset))) (regularSet_lt H)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hc,hd⟩),
    card_union_of_disjoint hs] at hb
  have := ha.third
  have := h.third
  have := k.third
  omega

end SemisimpleCentralizer

end TruthMines.ZetaMultiplicity.Split

end

/-!
## A two-term formula for semisimple sums in every subgroup

A self-normalizing torus occurs twice. A missing term is represented
by the trivial subgroup. The resulting formula is symmetric.
-/

section

open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G]

def classMean (f : G → ℝ) (H : Subgroup G) : ℝ :=
  (∑ x : H, f x.val) / Nat.card H

theorem mul_classMean (f : G → ℝ) (H : Subgroup G) :
    (Nat.card H : ℝ) * classMean f H = ∑ x : H, f x.val := by
  have := Nat.card_pos (α := H)
  rw [classMean, mul_div_cancel₀ _ (by positivity)]

def offIdentity (f : G → ℝ) (H : Subgroup G) : ℝ :=
  classMean f H - f 1 / Nat.card H

theorem offIdentity_bot (f : G → ℝ) : offIdentity f ⊥ = 0 := by
  rw [offIdentity, classMean]
  simp [Subgroup.mem_bot.mp (default : ↥(⊥ : Subgroup G)).prop]

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

def TorusPart (H C : Subgroup SL(2,F)) : Prop :=
  C = ⊥ ∨ SemisimpleCentralizer H C

structure TwoTori (H C D : Subgroup SL(2,F)) : Prop where
  left : TorusPart H C
  right : TorusPart H D
  cover : regularSet H = bundle H C ∪ bundle H D
  even : C ≠ D → C ≠ ⊥ → D ≠ ⊥ → 2 ∣ Nat.card H
  formula : ∀ f : SL(2,F) → ℝ, (∀ ⦃x y⦄, IsConj x y → f x = f y) →
    2 * ∑ y ∈ regularSet H, f y.val =
      (Nat.card H : ℝ) * (offIdentity f C + offIdentity f D)

omit [CharP F 2] in
theorem TwoTori.symm (h : TwoTori H C D) : TwoTori H D C where
  left := h.right
  right := h.left
  cover := h.cover.trans (union_comm _ _)
  even := fun e a b => h.even (Ne.symm e) b a
  formula := fun f hf => by rw [h.formula f hf, add_comm]

omit [CharP F 2] in
theorem bundle_bot (H : Subgroup SL(2,F)) : bundle H ⊥ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hn,w,hh⟩ := mem_bundle.mp hy
  exact hn ((MulAut.conj w.val).injective ((Subgroup.mem_bot.mp hh).trans (map_one _).symm))

private theorem sum_conjugates (h : SemisimpleCentralizer H C) {n : ℕ}
    (he : Nat.card (reducer H C) = n * Nat.card C)
    (f : SL(2,F) → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    (n : ℝ) * ∑ y ∈ bundle H C, f y.val = (Nat.card H : ℝ) * offIdentity f C := by
  have := Nat.card_pos (α := C)
  have hh := bundle_sum f hf h.le h.disjoint
  rw [he, Nat.cast_mul] at hh
  rw [offIdentity, classMean, ← sub_div, ← mul_div_assoc, eq_div_iff (by positivity)]
  exact (by linear_combination hh)

theorem twoTori_of_disjoint (h : SemisimpleCentralizer H C)
    (k : SemisimpleCentralizer H D) (hs : Disjoint (bundle H C) (bundle H D)) :
    TwoTori H C D := by
  have he := h.double_of_two k hs
  have hk := k.double_of_two h hs.symm
  have hh := h.cover_of_two k hs
  refine ⟨Or.inr h, Or.inr k, hh, fun _ _ _ => ?_, ?_⟩
  · have hd : Nat.card (reducer H C) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
    rw [he] at hd
    exact dvd_trans (dvd_mul_right _ _) hd
  · intro f hf
    have hc := sum_conjugates h he f hf
    have hd := sum_conjugates k hk f hf
    rw [hh, sum_union hs]
    push_cast at hc hd
    linear_combination hc + hd

theorem twoTori_with (h : SemisimpleCentralizer H C) : ∃ D, TwoTori H C D := by
  by_cases he : regularSet H = bundle H C
  · rcases h.reducer_card with hn|hn
    · refine ⟨C, Or.inr h, Or.inr h, by rw [he, union_idempotent], fun e => (e rfl).elim, ?_⟩
      intro f hf
      have hh := sum_conjugates h (n := 1) (by rwa [one_mul]) f hf
      rw [he]
      push_cast at hh
      linear_combination 2 * hh
    · refine ⟨⊥, Or.inr h, Or.inl rfl, by rw [he, bundle_bot, union_empty],
        fun _ _ e => (e rfl).elim, ?_⟩
      intro f hf
      have hh := sum_conjugates h hn f hf
      rw [he, offIdentity_bot, add_zero]
      exact_mod_cast hh
  obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp (show ¬regularSet H ⊆ bundle H C from
    fun e => he (Subset.antisymm e h.subset))
  have hk : SemisimpleCentralizer H (H ⊓ cent y.val) :=
    ⟨_,y.prop,mem_regularSet.mp hy,rfl⟩
  exact ⟨_,twoTori_of_disjoint h hk (h.separate hk fun e =>
    hn (e.symm ▸ SemisimpleCentralizer.self hy))⟩

theorem twoTori (H : Subgroup SL(2,F)) : ∃ C D, TwoTori H C D := by
  rcases (regularSet H).eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨⊥,⊥,Or.inl rfl,Or.inl rfl,by simp [bundle_bot,h],fun e => (e rfl).elim,
      fun f _ => by simp [h,offIdentity_bot]⟩
  exact ⟨H ⊓ cent x.val,twoTori_with ⟨_,x.prop,mem_regularSet.mp hx,rfl⟩⟩

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Centralizer averages and the involution correction

For a real class function, the average over an arbitrary subgroup can be
read off from two torus averages, the value at one and the value on the
unique nontrivial involution class.
-/

section

open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

def invSet (H : Subgroup SL(2,F)) : Finset H :=
  univ.filter fun y : H => y.val ≠ 1 ∧ y.val * y.val = 1

abbrev invCount (H : Subgroup SL(2,F)) : ℕ := #(invSet H)

omit [CharP F 2] in
theorem mem_invSet {y : H} :
    y ∈ invSet H ↔ y.val ≠ 1 ∧ y.val * y.val = 1 := by
  simp [invSet]

theorem class_partition (H : Subgroup SL(2,F)) (f : SL(2,F) → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    (Nat.card H : ℝ) * classMean f H = f 1 +
      (invCount H : ℝ) * f (upper 1 1) + ∑ y ∈ regularSet H, f y.val := by
  have he : univ.erase (1 : H) = invSet H ∪ regularSet H := by
    ext y
    rw [mem_erase, mem_union, mem_invSet, mem_regularSet]
    have hne : y = 1 ↔ y.val = 1 := ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    simp only [mem_univ, and_true, ne_eq, hne, tr_zero]
    by_cases h : y.val = 1
    · simp [h]
    · simp [h, or_not]
  have hd : Disjoint (invSet H) (regularSet H) :=
    disjoint_left.mpr fun y hy hz => mem_regularSet.mp hz
      ((tr_zero _).mpr (mem_invSet.mp hy).2)
  have hc : ∑ y ∈ invSet H, f y.val = (invCount H : ℝ) * f (upper 1 1) := by
    rw [invCount, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro y hy
    exact (hf (single (mem_invSet.mp hy).1 (mem_invSet.mp hy).2)).symm
  rw [mul_classMean, ← add_sum_erase _ _ (mem_univ (1 : H)), he, sum_union hd, hc,
    Subgroup.coe_one, add_assoc]

theorem partition_size (H : Subgroup SL(2,F)) :
    Nat.card H = 1 + invCount H + #(regularSet H) := by
  have e := class_partition H (fun _ => 1) (fun _ _ _ => rfl)
  rw [mul_classMean] at e
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.card_eq_fintype_card] at e
  exact_mod_cast e

theorem TwoTori.size (h : TwoTori H C D) :
    (Nat.card H : ℝ) * (1 / (Nat.card C : ℝ) + 1 / Nat.card D) =
      2 * (1 + (invCount H : ℝ)) := by
  have hc : 0 < (Nat.card C : ℝ) := by exact_mod_cast (Nat.card_pos (α := C))
  have hd : 0 < (Nat.card D : ℝ) := by exact_mod_cast (Nat.card_pos (α := D))
  have e := h.formula (fun _ => 1) (fun _ _ _ => rfl)
  simp only [offIdentity, classMean, sum_const, nsmul_eq_mul, mul_one, card_univ,
    ← Nat.card_eq_fintype_card, div_self (ne_of_gt hc), div_self (ne_of_gt hd)] at e
  have hs : (Nat.card H : ℝ) = 1 + (invCount H : ℝ) + #(regularSet H) :=
    by exact_mod_cast partition_size H
  linear_combination e + 2 * hs

theorem TwoTori.mean (h : TwoTori H C D) (f : SL(2,F) → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    2 * (Nat.card H : ℝ) * classMean f H =
      (Nat.card H : ℝ) * (classMean f C + classMean f D) +
        2 * (invCount H : ℝ) * (f (upper 1 1) - f 1) := by
  have e := h.formula f hf
  unfold offIdentity at e
  linear_combination 2 * class_partition H f hf + e - f 1 * h.size

theorem translation_value (f : SL(2,F) → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    (Fintype.card F : ℝ) * classMean f (translations F) =
      f 1 + (Nat.card (torus F) : ℝ) * f (upper 1 1) := by
  have he : regularSet (translations F) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact mem_regularSet.mp hy ((tr_zero _).mpr (involutions.square y.val y.prop))
  have hc := partition_size (translations F)
  rw [he, card_empty, card_translations] at hc
  have ht : invCount (translations F) = Nat.card (torus F) := by rw [card_torus]; have := card_field F; omega
  have e := class_partition (translations F) f hf
  rwa [he, sum_empty, add_zero, card_translations, ht] at e

theorem TwoTori.weighted (h : TwoTori H C D) (f : SL(2,F) → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) (w : ℝ)
    (hw : (Nat.card (torus F) : ℝ) * w = f 1 - classMean f (translations F)) :
    2 * (Nat.card H : ℝ) * classMean f H =
      (Nat.card H : ℝ) * (classMean f C + classMean f D) -
        2 * (invCount H : ℝ) * (Fintype.card F : ℝ) * w := by
  have hq : (Fintype.card F : ℝ) = (Nat.card (torus F) : ℝ) + 1 := by
    rw [card_torus]
    exact_mod_cast card_field F
  have ht : (0 : ℝ) < Nat.card (torus F) := by exact_mod_cast (Nat.card_pos (α := torus F))
  have he : f (upper 1 1) - f 1 = -(Fintype.card F : ℝ) * w := by
    apply mul_left_cancel₀ (ne_of_gt ht)
    linear_combination -translation_value f hf + (Fintype.card F : ℝ) * hw + f 1 * hq
  rw [h.mean f hf, he]
  ring

end TruthMines.ZetaMultiplicity.Split

end

/-!
## Monotonicity of orders through abelian quotients

The fixed-field order for the smaller subgroup is the sum of all the
linear-character orders on the quotient. This gives monotonicity on
the interval from the translation group to the Borel.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Fintype G] [Field M] [NumberField M]
    {ρ : G →* Gal(M/ℚ)} {s : ℂ} {v : G → qbar}

namespace Heilbronn

theorem Local.mean (hv : Local ρ s v) (K : Subgroup G) :
    classMean (fun x => (v x : ℂ).re) K = (multiplicity (subfield ρ K) s : ℝ) := by
  have he := hv.fixed K.subtype K.subtype_injective
  rw [Subgroup.range_subtype, coeff] at he
  replace he := congrArg (fun z : qbar => (Nat.card K : qbar) * z) he
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at he
  simp only [Function.comp_apply, Subgroup.subtype_apply, MonoidHom.one_apply, mul_one] at he
  rw [classMean, div_eq_iff (by exact_mod_cast (Nat.card_pos (α := K)).ne'), mul_comm]
  have e := congrArg (fun z : qbar => (z : ℂ).re) he
  simpa [Complex.re_sum] using e

theorem Local.abelian (hv : Local ρ s v) {K J : Subgroup G} (hle : K ≤ J)
    (hc : ∀ x y : J, (x * y / (y * x)).val ∈ K) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ K) s := by
  let L := K.subgroupOf J
  have h (x y : J) : x * y / (y * x) ∈ L := hc x y
  let : L.Normal := by
    refine ⟨fun y hy x => ?_⟩
    simpa [div_eq_mul_inv, mul_assoc] using L.mul_mem (h x y) hy
  let : CommGroup (J ⧸ L) :=
    { (inferInstance : Group (J ⧸ L)) with
      mul_comm := fun x y => QuotientGroup.induction_on x fun a =>
        QuotientGroup.induction_on y fun b => QuotientGroup.eq_iff_div_mem.mpr (h a b) }
  let φ : Dual (J ⧸ L) →* Dual J :=
    { toFun := fun χ => χ.comp (QuotientGroup.mk' L)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk : common φ = L := by
    ext x
    rw [mem_common, ← QuotientGroup.eq_one_iff]
    change (∀ χ : Dual (J ⧸ L), χ (x : J ⧸ L) = 1) ↔ _
    constructor
    · intro he
      by_contra hn
      obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (J ⧸ L) qbar hn
      exact hχ (he χ)
    · intro he χ
      rw [he, map_one]
  have he := hv.weight_sum J.subtype_injective φ
  rw [hk, show L.map J.subtype = K from Subgroup.map_subgroupOf_eq_of_le hle,
    card_dual, ← L.card_eq_card_quotient_mul_card_subgroup] at he
  replace he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := J)).ne') he
  have ht : weight (v ∘ J.subtype) (φ 1) = multiplicity (subfield ρ J) s := by
    apply Int.cast_injective (α := qbar)
    rw [weight_cast hv.positive J.subtype_injective, map_one]
    have he := hv.fixed J.subtype J.subtype_injective
    rw [Subgroup.range_subtype] at he
    exact he
  rw [← he, ← ht]
  exact single_le_sum (f := fun χ => weight (v ∘ J.subtype) (φ χ))
    (fun _ _ => weight_nonneg _ _) (mem_univ _)

end Heilbronn

namespace Split

variable {F : Type} [Field F] [Fintype F] {K J : Subgroup SL(2,F)}

theorem affine_le {ρ : SL(2,F) →* Gal(M/ℚ)} {v : SL(2,F) → qbar} (hv : Heilbronn.Local ρ s v)
    (hu : Odd.translations F ≤ K) (hle : K ≤ J) (hb : J ≤ borel F) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ K) s := by
  apply hv.abelian hle
  intro x y
  apply hu
  let i := Subgroup.inclusion hb
  have he : projection F (i (x * y / (y * x))) = 1 := by
    rw [map_div, map_div, map_mul, map_mul, map_mul, map_mul, mul_comm, div_self']
  change (i (x * y / (y * x))).val ∈ Odd.translations F
  generalize i (x * y / (y * x)) = z at *
  obtain ⟨_,a,b,rfl⟩ := z
  rw [projection_upper] at he
  exact ⟨b,by rw [he]⟩

end Split
end TruthMines.ZetaMultiplicity

end

/-!
## Integer averages for constituent multiplicities and zeta orders

Both sets of integers satisfy the same permutation relations. The
subgroup average formula applies to both, although only one need come
from an actual representation.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G] {m : Subgroup G → ℤ}

structure ClassAverages (m : Subgroup G → ℤ) : Prop where
  respects : RespectsFixed m
  means : ∃ f : G → ℝ, (∀ ⦃x y⦄, IsConj x y → f x = f y) ∧
    ∀ K, classMean f K = (m K : ℝ)

theorem ClassAverages.cosets [TopologicalSpace G] [DiscreteTopology G] (i : Irr ℂ G) :
    ClassAverages (fun H => ((cosetRep H).mult i : ℤ)) where
  respects := by
    intro A B C D a b c d h
    dsimp only
    exact_mod_cast mult_identity A B C D a b c d h i
  means := by
    refine ⟨fun g => (i.rep.character g).re, ?_, ?_⟩
    · intro x y he
      obtain ⟨g,hg⟩ := isConj_iff.mp he
      dsimp only
      rw [← hg,i.rep.character_conj]
    · intro K
      rw [classMean, coset_average, Int.cast_natCast, mul_div_cancel_left₀ _
        (by exact_mod_cast (Nat.card_pos (α := K)).ne')]

theorem ClassAverages.orders {M : Type} [Field M] [NumberField M]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (s : ℂ) :
    ClassAverages (fun H => multiplicity (subfield ρ H) s) where
  respects := by
    intro A B C D a b c d h
    by_cases hz : 0 < s.re ∧ s.re < 1
    · simpa only [multiplicity, ite_eq_left hz] using order_identity ρ hρ A B C D a b c d h s
    · simp [multiplicity,hz]
  means := by
    obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
    refine ⟨fun x => (v x : ℂ).re, ?_, hv.mean⟩
    intro x y h
    dsimp only
    rw [hv.invariant h]

theorem ClassAverages.conjugate (h : ClassAverages m) (g : G) (K : Subgroup G) :
    m (K.map (MulAut.conj g).toMonoidHom) = m K := by
  obtain ⟨f,hf,hm⟩ := h.means
  apply Int.cast_injective (α := ℝ)
  let e := (MulAut.conj g).toMonoidHom
  have he : Function.Injective e := (MulAut.conj g).injective
  rw [← hm, ← hm K, classMean, classMean, Subgroup.card_map_of_injective he,
    ← Equiv.sum_comp (K.equivMapOfInjective e he).toEquiv]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact (hf (isConj_iff.mpr ⟨g, rfl⟩)).symm

namespace Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {a : Subgroup SL(2,F) → ℤ}

theorem TwoTori.balance (h : TwoTori H C D) (ha : ClassAverages a) {w : ℤ}
    (hw : (Nat.card (torus F) : ℤ) * w = a ⊥ - a (translations F)) :
    2 * (Nat.card H : ℤ) * a H = (Nat.card H : ℤ) * (a C + a D) -
      2 * (invCount H : ℤ) * Fintype.card F * w := by
  obtain ⟨f,hf,hm⟩ := ha.means
  have h1 : f 1 = (a ⊥ : ℝ) := by
    have := offIdentity_bot f
    rwa [offIdentity, hm, Subgroup.card_bot, Nat.cast_one, div_one, sub_eq_zero, eq_comm] at this
  have he := h.weighted f hf w (by rw [h1,hm]; exact_mod_cast hw)
  rw [hm, hm C, hm D] at he
  exact_mod_cast he

end Split
end TruthMines.ZetaMultiplicity

end
