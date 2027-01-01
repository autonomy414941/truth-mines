module

public import TruthMines.Results.ZetaMultiplicity.LinearCore
import all TruthMines.Results.ZetaMultiplicity.Density
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TruthMines.Core.NumberTheory.Arith.Artin.Line
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FieldSimp
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
import TruthMines.Core.NumberTheory.Arith.Artin.ScalarAction
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Heilbronn Characters and Signed Counting

Conjugate sums, local Heilbronn character and bounds, Aramata-Brauer, rigidity, abelian Fourier coefficients, character weights, signed counting, and certified minorants.
-/

@[expose] public noncomputable section
/-!
## Summing over conjugate subgroups with trivial intersections

We sum a class function over the union of the conjugates of a subgroup,
excluding the identity. Double counting gives a factor of the relative
normalizer order, without choosing representatives of its cosets.
-/

section

open scoped Classical
open Finset Subgroup

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] {H C : Subgroup G}

def reducer (H C : Subgroup G) : Subgroup G := H ⊓ normalizer (C : Set G)

def DisjointConjugates (H C : Subgroup G) : Prop :=
  ∀ x ∈ C, x ≠ 1 → ∀ g ∈ H, MulAut.conj g x ∈ C → g ∈ normalizer (C : Set G)

variable [Fintype G]

def bundle (H C : Subgroup G) : Finset H :=
  univ.filter fun y : H => y.val ≠ 1 ∧ ∃ g : H, MulAut.conj g.val y.val ∈ C

theorem mem_bundle {y : H} :
    y ∈ bundle H C ↔ y.val ≠ 1 ∧ ∃ g : H, MulAut.conj g.val y.val ∈ C := by
  simp [bundle]

private theorem column (f : G → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) (hc : C ≤ H) (g : H) :
    ∑ y : H, (if y.val ≠ 1 ∧ MulAut.conj g.val y.val ∈ C then f y.val else 0) =
      ∑ x : C, f x.val - f 1 := by
  rw [← sum_filter, ← Subgroup.coe_one C, ← sum_erase_eq_sub (f := fun x : C => f x.val) (a := (1 : C)) (h := mem_univ _)]
  simp only [Subgroup.coe_one]
  symm
  let i : C → H := fun x => g⁻¹ * ⟨x.val, hc x.property⟩ * g
  have hi (x : C) : MulAut.conj g.val (i x).val = x.val := by
    simp [i, MulAut.conj_apply, mul_assoc]
  refine sum_bij (fun x _ => i x) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, by rw [hi]; exact x.property⟩
    intro he
    exact (mem_erase.mp hx).1 (Subtype.ext ((hi x).symm.trans (by simp [he])))
  · intro x _ y _ e
    exact Subtype.ext (by rw [← hi, ← hi y, e])
  · intro y hy
    obtain ⟨_, hn, h⟩ := mem_filter.mp hy
    refine ⟨⟨_, h⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
    · intro he
      apply hn
      apply (MulAut.conj g.val).injective
      rw [map_one]
      exact congrArg Subtype.val he
    · exact Subtype.ext ((MulAut.conj g.val).injective (hi _))
  · intro x _
    exact hf (isConj_iff.mpr ⟨g.val⁻¹, by simp [i]⟩)

private theorem row (f : G → ℝ) (hu : DisjointConjugates H C) (y : H) :
    ∑ g : H, (if y.val ≠ 1 ∧ MulAut.conj g.val y.val ∈ C then f y.val else 0) =
      if y ∈ bundle H C then (Nat.card (reducer H C) : ℝ) * f y.val else 0 := by
  split_ifs with h
  · obtain ⟨hn, w, hw⟩ := mem_bundle.mp h
    have hu' (g : H) (hg : MulAut.conj g.val y.val ∈ C) :
        g.val * w.val⁻¹ ∈ reducer H C := by
      refine ⟨H.mul_mem g.property (H.inv_mem w.property), hu _ hw ?_ _
        (H.mul_mem g.property (H.inv_mem w.property)) ?_⟩
      · exact fun he => hn ((MulAut.conj w.val).injective (he.trans (map_one _).symm))
      · simpa [MulAut.conj_apply, mul_assoc] using hg
    rw [← sum_filter, Nat.card_eq_fintype_card, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    symm
    refine sum_bij (fun l _ => (⟨l.val, l.property.1⟩ : H) * w) ?_ ?_ ?_ (by intros; rfl)
    · intro l _
      refine mem_filter.mpr ⟨mem_univ _, hn, ?_⟩
      rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply]
      exact (mem_normalizer_iff.mp l.property.2 _).mp hw
    · intro l _ m _ e
      exact Subtype.ext (congrArg (fun x : H => x.val) (mul_right_cancel e))
    · intro g hg
      exact ⟨⟨_, hu' g (mem_filter.mp hg).2.2⟩, mem_univ _,
        Subtype.ext (by simp)⟩
  · exact sum_eq_zero fun g _ => ite_eq_right fun e => h (mem_bundle.mpr ⟨e.1, g, e.2⟩)

theorem bundle_sum (f : G → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y)
    (hc : C ≤ H) (hu : DisjointConjugates H C) :
    (Nat.card (reducer H C) : ℝ) * ∑ y ∈ bundle H C, f y.val =
      (Nat.card H : ℝ) * (∑ x : C, f x.val - f 1) := by
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => row f hu y)
  rw [sum_comm] at e
  simp_rw [column f hf hc] at e
  rw [← sum_filter, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at e
  rw [Nat.card_eq_fintype_card (α := H)]
  simpa using e.symm

end TruthMines.ZetaMultiplicity

end

/-!
## Permutation identities for fixed fields of a given action

Realize all the subfields of one extension simultaneously inside the
complex numbers. This lets us transport permutation-character identities
directly to the zeta orders of the original fixed fields.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {M G : Type} [Field M] [NumberField M] [Group G]
  (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ in
theorem subfield_degree (H : Subgroup G) :
    Nat.card H * Module.finrank ℚ (subfield ρ H) = Module.finrank ℚ M := by
  rw [mul_comm, ← Subgroup.card_map_of_injective (K := H) hρ,
    ← IntermediateField.finrank_fixedField_eq_card, Module.finrank_mul_finrank]

variable [Finite G]

include hρ in
private theorem simultaneous :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (π : GK K →* G),
      Function.Surjective π ∧ ∀ H : Subgroup G,
        ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E),
          K ≤ E ∧ GKrel K E = H.comap π ∧ zetaOrder E = zetaOrder (subfield ρ H) := by
  obtain ⟨K, L, iK, iL, π, e, hπ, hk, a, ha⟩ := field_quotient ρ hρ
  refine ⟨K, iK, π, hπ, fun H => ?_⟩
  obtain ⟨E, iE, eE, hE, hdeg⟩ := fixed_field e π hπ hk.symm H
  have he : E ≤ L := by
    apply (GKrel_le_iff e).mp
    rw [hE, ← hk]
    exact Subgroup.comap_mono (show (⊥ : Subgroup G) ≤ H from bot_le)
  let f := a.toRatAlgEquiv.toAlgHom.comp (IntermediateField.inclusion he)
  have hf (x : E) : f x ∈ subfield ρ H := by
    rw [subfield, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨σ, rfl⟩ := hπ g
    apply (ha σ (IntermediateField.inclusion he x)).mp
    have hm : σ ∈ GKrel K E := by rw [hE]; exact hg
    exact (mem_GK E).mp (mem_GKrel.mp hm) _ x.property
  let p : E →ₐ[ℚ] subfield ρ H := f.codRestrict (subfield ρ H).toSubalgebra hf
  have hd : Module.finrank ℚ E = Module.finrank ℚ (subfield ρ H) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥H))
    rw [hdeg, subfield_degree ρ hρ]
    exact a.toRatAlgEquiv.toLinearEquiv.finrank_eq
  have hs : Function.Surjective p :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := p.toLinearMap)).mp p.injective
  exact ⟨E, iE, eE, hE, zetaOrder_congr (AlgEquiv.ofBijective p ⟨p.injective, hs⟩).toRingEquiv⟩

include hρ in
theorem order_identity (H₁ H₂ H₃ H₄ : Subgroup G) (a b c d : ℕ)
    (h : ∀ g, a * fixed g H₁ + b * fixed g H₂ = c * fixed g H₃ + d * fixed g H₄) (s : ℂ) :
    (a : ℤ) * zetaOrder (subfield ρ H₁) s + b * zetaOrder (subfield ρ H₂) s =
    (c : ℤ) * zetaOrder (subfield ρ H₃) s + d * zetaOrder (subfield ρ H₄) s := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
  obtain ⟨A, iA, eA, hA, zA⟩ := he H₁
  obtain ⟨B, iB, eB, hB, zB⟩ := he H₂
  obtain ⟨C, iC, eC, hC, zC⟩ := he H₃
  obtain ⟨D, iD, eD, hD, zD⟩ := he H₄
  have hc : (((permutation K A).copies a).prod ((permutation K B).copies b)).character =
      (((permutation K C).copies c).prod ((permutation K D).copies d)).character := by
    simp only [character_prod, character_copies]
    funext g
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, perm_val π hπ hA, perm_val π hπ hB,
      perm_val π hπ hC, perm_val π hπ hD]
    exact_mod_cast h (π g)
  have ha := isAdditive_ordL (K := K) ∅ s
  have hh := ha.congr hc
  simp only [ha.prod, ha.copies, permutation, order_perm eA, order_perm eB, order_perm eC,
    order_perm eD, nsmul_eq_mul, zA, zB, zC, zD] at hh
  exact hh

end TruthMines.ZetaMultiplicity

end

/-!
## Signed combinations of zero counts

The main term in a signed zero count is additive even when the fields
have common zeros. Record the coefficient of T log(T) / π to retain
the cancellations in a pointwise inequality.
-/

section

open Filter Real Topology
open scoped Classical

namespace TruthMines.ZetaMultiplicity

/-- A signed integral combination of zeta orders, allowing division
when the quotient is still integral. The weight records the same linear
combination of absolute field degrees. -/
inductive HasMass : (ℂ → ℤ) → ℝ → Prop
  | zeta (K : Type) [Field K] [NumberField K] :
      HasMass (multiplicity K) (Module.finrank ℚ K)
  | zero : HasMass (fun _ => 0) 0
  | sub {m a : ℂ → ℤ} {w v : ℝ} (hm : HasMass m w) (ha : HasMass a v) :
      HasMass (fun z => m z - a z) (w-v)
  | mul {m : ℂ → ℤ} {w : ℝ} (hm : HasMass m w) (k : ℕ) :
      HasMass (fun z => (k : ℤ) * m z) (k*w)
  | of_mul {m : ℂ → ℤ} {w : ℝ} {k : ℕ} (hk : 0 < k)
      (hm : HasMass (fun z => (k : ℤ) * m z) ((k:ℝ)*w)) : HasMass m w

structure GlobalCount (m : ℂ → ℤ) (w : ℝ) : Prop where
  support : ∀ x : ℝ, ∃ S : Finset ℂ, ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S
  asymptotic : Tendsto (fun x => heightCount m x / scale x) atTop (𝓝 (w / π))

namespace GlobalCount

variable {m a : ℂ → ℤ} {w v : ℝ}

theorem zeta (K : Type) [Field K] [NumberField K] :
    GlobalCount (multiplicity K) (Module.finrank ℚ K) :=
  ⟨fun x => ⟨zerosUpTo K x, fun z hz hn => (mem_zerosUpTo K x z).mpr ⟨hz, hn⟩⟩,
    riemannVonMangoldt K⟩

theorem sub (hm : GlobalCount m w) (ha : GlobalCount a v) :
    GlobalCount (fun z => m z - a z) (w-v) := by
  have hs (x : ℝ) : ∃ S : Finset ℂ,
      (∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S) ∧
      (∀ z : ℂ, |z.im| ≤ x → a z ≠ 0 → z ∈ S) ∧
      (∀ z : ℂ, |z.im| ≤ x → m z - a z ≠ 0 → z ∈ S) := by
    obtain ⟨S, hS⟩ := hm.support x
    obtain ⟨T, hT⟩ := ha.support x
    refine ⟨S ∪ T, fun z hz hn => Finset.mem_union_left _ (hS z hz hn),
      fun z hz hn => Finset.mem_union_right _ (hT z hz hn), fun z hz hn => ?_⟩
    by_cases h : m z = 0
    · exact Finset.mem_union_right _ (hT z hz (fun he => hn (by rw [h, he, sub_zero])))
    · exact Finset.mem_union_left _ (hS z hz h)
  refine ⟨fun x => (hs x).imp fun _ h => h.2.2, ?_⟩
  rw [sub_div]
  refine (hm.asymptotic.sub ha.asymptotic).congr fun x => ?_
  obtain ⟨S, hS, hT, hU⟩ := hs x
  rw [height_sum _ _ hS, height_sum _ _ hT, height_sum _ _ hU, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp

theorem mul (hm : GlobalCount m w) (k : ℕ) :
    GlobalCount (fun z => (k : ℤ) * m z) (k*w) := by
  have hs (x : ℝ) (S : Finset ℂ) (hS : ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S)
      (z : ℂ) (hz : |z.im| ≤ x) (hn : (k : ℤ) * m z ≠ 0) : z ∈ S :=
    hS z hz (right_ne_zero_of_mul hn)
  refine ⟨fun x => (hm.support x).imp (hs x), ?_⟩
  rw [mul_div_assoc]
  refine (hm.asymptotic.const_mul (k : ℝ)).congr fun x => ?_
  obtain ⟨S, hS⟩ := hm.support x
  rw [height_sum _ _ hS, height_sum _ _ (hs _ _ hS), ← mul_div_assoc, Finset.mul_sum]
  simp [mul_ite]

theorem zero : GlobalCount (fun _ => 0) 0 := by
  refine ⟨fun x => ⟨∅, by simp⟩, ?_⟩
  simp [heightCount]

theorem of_mul {k : ℕ} (hk : 0 < k)
    (hm : GlobalCount (fun s => (k : ℤ) * m s) ((k : ℝ)*w)) : GlobalCount m w := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  have hs (x : ℝ) : ∃ S : Finset ℂ, ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S := by
    obtain ⟨S, hS⟩ := hm.support x
    exact ⟨S, fun z hz h => hS z hz (mul_ne_zero (by positivity) h)⟩
  refine ⟨hs, ?_⟩
  have hc := hm.asymptotic.const_mul (k : ℝ)⁻¹
  rw [← mul_div_assoc, inv_mul_cancel_left₀ hn] at hc
  refine hc.congr fun x => ?_
  obtain ⟨S, hS⟩ := hs x
  have hT : ∀ z : ℂ, |z.im| ≤ x → (k : ℤ) * m z ≠ 0 → z ∈ S :=
    fun z hz h => hS z hz (right_ne_zero_of_mul h)
  rw [height_sum _ _ hT, height_sum _ _ hS, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp [inv_mul_cancel_left₀ hn]

end GlobalCount

namespace HasMass

variable {m a : ℂ → ℤ} {w v : ℝ}

theorem add (hm : HasMass m w) (ha : HasMass a v) :
    HasMass (fun z => m z + a z) (w+v) := by
  simpa using hm.sub (zero.sub ha)

theorem count (hm : HasMass m w) : GlobalCount m w := by
  induction hm with
  | zeta K => exact GlobalCount.zeta K
  | zero => exact GlobalCount.zero
  | sub _ _ ih ia => exact ih.sub ia
  | mul _ k ih => exact ih.mul k
  | of_mul hk _ ih => exact GlobalCount.of_mul hk ih

theorem support (hm : HasMass m w) (x : ℝ) :
    ∃ S : Finset ℂ, ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S := hm.count.support x

theorem asymptotic (hm : HasMass m w) :
    Tendsto (fun x => heightCount m x / scale x) atTop (𝓝 (w / π)) := hm.count.asymptotic

theorem fixedField {M G : Type} [Field M] [NumberField M] [Group G] [Finite G]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (H : Subgroup G) :
    HasMass (multiplicity (subfield ρ H)) ((Module.finrank ℚ M : ℝ) / Nat.card H) := by
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  rw [← subfield_degree ρ hρ H, Nat.cast_mul, mul_div_cancel_left₀ _ hh.ne']
  exact zeta _

theorem bound (hm : HasMass m w) (K : Type) [Field K] [NumberField K]
    {n k : ℕ} (hk : 0 < k) (hle : ∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z) :
    w / ((k : ℝ) * Module.finrank ℚ K) ≤ liminf (proportion K n) atTop := by
  have hp : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hc := hm.asymptotic.div ((riemannVonMangoldt K).const_mul (k : ℝ)) (by positivity)
  rw [← mul_div_assoc, div_div_div_cancel_right₀ pi_ne_zero] at hc
  apply lower_density _ _ hc
  filter_upwards [eventually_gt_atTop 1,
    (total_limit K).eventually (eventually_gt_atTop 0)] with x hx hK
  rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ (scale_pos hx).ne', proportion]
  rw [div_le_div_iff₀ (by positivity) hK, mul_left_comm, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hK.le
  obtain ⟨S, hS⟩ := hm.support x
  have hL : ∀ z : ℂ, |z.im| ≤ x → large n (multiplicity K) z ≠ 0 → z ∈ S ∪ zerosUpTo K x :=
    fun z hz hn => Finset.mem_union_right _ ((mem_zerosUpTo K x z).mpr
      ⟨hz, fun he => hn (by simp [large, he])⟩)
  rw [height_sum _ _ (S := S ∪ zerosUpTo K x) (fun z hz hn => Finset.mem_union_left _ (hS z hz hn)),
    height_sum _ _ hL, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |z.im| ≤ x
  · simp only [ite_eq_left hz]
    exact_mod_cast hle z
  · simp [hz]

end HasMass

end TruthMines.ZetaMultiplicity

end

/-!
## Density bounds by pointwise minorants

We keep track of the mechanism producing a positive lower proportion.
The same minorants can be tested locally, even though a global density
alone need not give any control of gaps.
-/

section

open Filter

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def minorants : Set ℝ :=
  {b | ∃ (m : ℂ → ℤ) (w : ℝ) (k : ℕ), HasMass m w ∧ 0 < k ∧
    (∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z) ∧
      b = w / ((k : ℝ) * Module.finrank ℚ K)}

/-- Best lower proportion obtainable from signed zeta-order minorants. -/
def certifiedDensity : ℝ := sSup (minorants K n)

private theorem minorant_le {b : ℝ} (hb : b ∈ minorants K n) :
    b ≤ liminf (proportion K n) atTop := by
  obtain ⟨_,_,_,hm,hk,hle,rfl⟩ := hb
  exact hm.bound K hk hle

private theorem minorants_nonempty : (minorants K n).Nonempty := by
  refine ⟨0,fun _ => 0,0,1,.zero,Nat.one_pos,fun z => ?_,by simp⟩
  have := multiplicity_nonneg K z
  simp only [large,Nat.cast_one,one_mul]
  split <;> omega

theorem certified_le : certifiedDensity K n ≤ liminf (proportion K n) atTop := by
  exact csSup_le (minorants_nonempty K n) fun _ => minorant_le K n

theorem certified_positive (h : 0 < certifiedDensity K n) :
    ∃ (m : ℂ → ℤ) (w : ℝ) (k : ℕ), HasMass m w ∧ 0 < k ∧ 0 < w ∧
      ∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z := by
  obtain ⟨b,⟨m,w,k,hm,hk,hle,rfl⟩,hp⟩ := exists_lt_of_lt_csSup (minorants_nonempty K n) h
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  exact ⟨m,w,k,hm,hk,(div_pos_iff_of_pos_right (by positivity)).mp hp,hle⟩

theorem HasMass.certify {m : ℂ → ℤ} {w : ℝ} (hm : HasMass m w)
    (K : Type) [Field K] [NumberField K]
    {n k : ℕ} (hk : 0 < k) (hle : ∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z) :
    w / ((k : ℝ) * Module.finrank ℚ K) ≤ certifiedDensity K n :=
  le_csSup ⟨_,fun _ => minorant_le K n⟩ ⟨m,w,k,hm,hk,hle,rfl⟩

end TruthMines.ZetaMultiplicity

end

/-!
## FrobeniusOrders
-/

section

/-! # The divisibility of the loss for a Frobenius pair -/


namespace TruthMines.ZetaMultiplicity.FrobeniusPair

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {C U : Subgroup G} (h : FrobeniusPair C U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hρ

theorem loss (s : ℂ) :
    multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s =
      (Nat.card C : ℤ) * (multiplicity (subfield ρ C) s -
        multiplicity (subfield ρ (C ⊔ U)) s) := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have hh := order_identity ρ hρ C U ⊥ (C ⊔ U) (Nat.card C) 1 1 (Nat.card C)
      (fun x => by simpa only [one_mul] using h.relation x) s
    simp only [Nat.cast_one, one_mul] at hh
    simp only [multiplicity, ite_eq_left hs, mul_sub]
    omega
  · simp [multiplicity, hs]

theorem divides (s : ℂ) :
    (Nat.card C : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s := by
  exact ⟨_,h.loss ρ hρ s⟩

end TruthMines.ZetaMultiplicity.FrobeniusPair

end

/-!
## The local Heilbronn character

For the finite Galois extension L/K, weight each irreducible character
by the order of its Artin L-function. These integers may have either
sign. Frobenius reciprocity shows that restriction to the subgroup
corresponding to an intermediate field agrees with the analogous
construction over that field.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K E L : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] [NumberField L]

variable (K L) in
omit [NumberField K] in
abbrev spectrum := (perm qbar (isOpen_GKrel (K := K) (L := L))).constituents

omit [NumberField K] in
theorem mem_spectrum [(GKrel K L).Normal] (i : Irr qbar (GK K)) :
    i ∈ spectrum K L ↔ GKrel K L ≤ i.rep.ρ.ker :=
  mem_constituents_perm isOpen_GKrel i

omit [NumberField K] in
theorem contains [(GKrel K L).Normal] {A : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker) :
    A.constituents ⊆ spectrum K L := by
  intro i hi
  rw [mem_spectrum]
  exact (stable_ker (GKrel K L)).of_mult_pos ha ((A.mem_constituents i).mp hi)

variable [ComplexTheory]

variable (K L) in
def theta (s : ℂ) (g : GK K) : qbar :=
  ∑ i ∈ spectrum K L, (i.rep.ordL ∅ s : qbar) * i.character g

section
variable [Reciprocity] [Thesis.LTheory.{0}]

theorem order_sum [(GKrel K L).Normal] (e : K ≤ L) (s : ℂ) :
    zetaOrder L s = ∑ i ∈ spectrum K L, (i.rep.dim : ℤ) * i.rep.ordL ∅ s := by
  rw [← order_perm e, (isAdditive_ordL ∅ s).decomp _ (spectrum K L) (Finset.Subset.refl _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mult, pair_comm, pair_perm_of_le_ker _ _ ((mem_spectrum _).mp hi), nsmul_eq_mul]

end

theorem restriction [(GKrel K L).Normal] [(GKrel E L).Normal] (e : K ≤ E) (l : E ≤ L)
    (s : ℂ) (g : GK E) :
    theta K L s (inclusion_GK e g) = theta E L s g := by
  have hr (i : Irr qbar (GK K)) (hi : i ∈ spectrum K L) :
      i.character (inclusion_GK e g) =
        ∑ j ∈ spectrum E L, (((i.rep.res e).mult j : ℕ) : qbar) * j.character g := by
    have hk : GKrel E L ≤ (i.rep.res e).ρ.ker := by
      intro x hx
      exact (mem_spectrum (K := K) (L := L) i).mp hi
        (show inclusion_GK e x ∈ GKrel K L from hx)
    rw [← i.character_rep, ← character_res _ e, character_decomp _ _ (contains hk)]
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
  have ho (j : Irr qbar (GK E)) (hj : j ∈ spectrum E L) :
      (j.rep.ordL ∅ s : qbar) = ∑ i ∈ spectrum K L, (i.rep.ordL ∅ s : qbar) *
        ((i.rep.res e).mult j : qbar) := by
    have hk := j.rep.le_ker_ind e l ((mem_spectrum _).mp hj)
    have he := (isAdditive_ordL (K := K) ∅ s).decomp _ _ (contains hk)
    rw [ordL_ind, show overPlaces (inc e) ∅ = ∅ by ext; simp] at he
    rw [he, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, pair_ind_left, mult, mul_comm]
  unfold theta
  calc
    _ = ∑ i ∈ spectrum K L, ∑ j ∈ spectrum E L, (i.rep.ordL ∅ s : qbar) *
        ((i.rep.res e).mult j : qbar) * j.character g := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hr i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ho j hj, Finset.sum_mul]

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## Bounding the local character by its value at one

Each element belongs to a cyclic subgroup. Over the corresponding
intermediate field all the relevant irreducibles have dimension one,
so the coefficients of the restricted character are nonnegative.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K E L : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] [NumberField L]

theorem norm_integer (n : ℤ) : ‖(n : qbar)‖ = |(n : ℝ)| := by
  change ‖qbar.val (n : qbar)‖ = _
  rw [map_intCast, Complex.norm_intCast]

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem abelian_bound [(GKrel K L).Normal] (e : K ≤ L)
    (hc : commutator (GK K) ≤ GKrel K L) {s : ℂ} (hs : s ≠ 1) (g : GK K) :
    ‖theta K L s g‖ ≤ (zetaOrder L s : ℝ) := by
  rw [order_sum e, Int.cast_sum]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hd := i.irred.dim_of_commutator_le (hc.trans ((mem_spectrum _).mp hi))
  obtain ⟨χ, hχ⟩ := i.rep.exists_toArtin hd
  have hn := (isAdditive_ordL ∅ s).congr hχ
  have hu : ‖χ g‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨orderOf χ, χ.orderOf_pos, by rw [← CFT.Char.pow_apply, pow_orderOf_eq_one]; rfl⟩
  have hp := char_nonneg χ hs
  rw [norm_mul, ← i.character_rep, hχ, Char.toArtin_character, hu, mul_one, hn, hd]
  rw [norm_integer, abs_of_nonneg (by exact_mod_cast hp)]
  simp

variable {G : Type} [Group G]

omit [ComplexTheory] [Reciprocity] [Thesis.LTheory] [NumberField K] [NumberField E] [NumberField L] in
theorem quotient_ker (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker) (e : K ≤ E)
    {H : Subgroup G} (hE : GKrel K E = H.comap π) :
    ∃ f : GK E →* H, Function.Surjective f ∧ GKrel E L = f.ker := by
  let f : GK E →* H := (π.comp (inclusion_GK e)).codRestrict H (fun x => by
    change inclusion_GK e x ∈ H.comap π
    rw [← hE]
    exact x.property)
  refine ⟨f, ?_, ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := hπ y
    have hm : g ∈ GKrel K E := by rw [hE, Subgroup.mem_comap, hg]; exact y.property
    exact ⟨⟨g.val, hm⟩, Subtype.ext hg⟩
  ext x
  change inclusion_GK e x ∈ GKrel K L ↔ f x = 1
  rw [hk]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

omit [ComplexTheory] [Reciprocity] [Thesis.LTheory] [NumberField K] [NumberField L] in
theorem normal (π : GK K →* G) (hk : GKrel K L = π.ker) : (GKrel K L).Normal := by
  rw [hk]
  infer_instance

theorem bound [Finite G] (e : K ≤ L) (π : GK K →* G) (hπ : Function.Surjective π)
    (hk : GKrel K L = π.ker) {s : ℂ} (hs : s ≠ 1) (g : GK K) :
    ‖theta K L s g‖ ≤ (zetaOrder L s : ℝ) := by
  let H := Subgroup.zpowers (π g)
  obtain ⟨E, iE, h, hE, _⟩ := fixed_field e π hπ hk H
  have hL : E ≤ L := by
    apply (GKrel_le_iff e).mp
    rw [hk, hE]
    exact Subgroup.comap_mono (show (⊥ : Subgroup G) ≤ H from bot_le)
  obtain ⟨f, _, hf⟩ := quotient_ker π hπ hk h hE
  let := normal π hk
  let := normal f hf
  have hg : g ∈ GKrel K E := by
    rw [hE]
    exact Subgroup.mem_zpowers (π g)
  let x : GK E := ⟨g.val, hg⟩
  change ‖theta K L s (inclusion_GK h x)‖ ≤ _
  rw [restriction h hL]
  apply abelian_bound hL _ hs
  rw [hf]
  exact Abelianization.commutator_subset_ker f

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## Aramata–Brauer for the orders of Dedekind zeta functions

For any finite group of automorphisms, the order at a nontrivial
zero of the zeta function of the fixed field cannot exceed that in
the original field. We average the Heilbronn character and use the
bound coming from its cyclic restrictions.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

namespace Heilbronn

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

section
variable [(GKrel K L).Normal] [Fintype (GK K ⧸ GKrel K L)]

omit [NumberField K] in
theorem trivial_average {A : Artin qbar (GK K)} (h : GKrel K L ≤ A.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (triv qbar (GK K)).pair A =
    ∑ y : GK K ⧸ GKrel K L, A.character y.out := by
  have hk : GKrel K L ≤ (triv qbar (GK K)).ρ.ker := fun _ _ => rfl
  rw [← pair_quotient _ _ (GKrel K L) hk h, pair_eq_sum, mul_inv_cancel_left₀]
  · apply Finset.sum_congr rfl
    intro y _
    have he := y.out_eq
    conv_lhs => rw [← he]
    rw [← QuotientGroup.mk_inv, character_quotient, character_quotient, character_triv,
      Pi.one_apply, mul_one]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem theta_average (s : ℂ) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (zetaOrder K s : qbar) =
      ∑ y : GK K ⧸ GKrel K L, theta K L s y.out := by
  have ht : (triv qbar (GK K)).ordL ∅ s = zetaOrder K s := by
    rw [← ord_one K]
    apply (isAdditive_ordL ∅ s).congr
    rw [character_triv, Char.toArtin_character]
    rfl
  have hk : GKrel K L ≤ (triv qbar (GK K)).ρ.ker := fun _ _ => rfl
  rw [← ht, (isAdditive_ordL ∅ s).decomp _ _ (contains hk), Int.cast_sum, Finset.mul_sum]
  unfold theta
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, ← mul_assoc,
    trivial_average ((mem_spectrum _).mp hi), ← Irr.character_rep, mul_comm, Finset.mul_sum]

end

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem aramata {G : Type} [Group G] [Finite G] (e : K ≤ L)
    (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker)
    {s : ℂ} (hs : s ≠ 1) : zetaOrder K s ≤ zetaOrder L s := by
  let := normal π hk
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  let n := Nat.card (GK K ⧸ GKrel K L)
  have he := theta_average (K := K) (L := L) s
  rw [← Int.cast_natCast, ← Int.cast_mul] at he
  have hh : ‖((↑n * zetaOrder K s : ℤ) : qbar)‖ ≤ (n : ℝ) * (zetaOrder L s : ℝ) := by
    rw [he]
    apply le_trans (norm_sum_le _ _)
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun y : GK K ⧸ GKrel K L => fun _ => bound e π hπ hk hs y.out)
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, n, Nat.card_eq_fintype_card] using h
  rw [norm_integer] at hh
  have hl := le_trans (le_abs_self _) hh
  have hn : 0 < (n : ℤ) := by exact_mod_cast Nat.card_pos (α := GK K ⧸ GKrel K L)
  exact le_of_mul_le_mul_left (by exact_mod_cast hl) hn

end Heilbronn

theorem fixed_le_top {M G : Type} [Field M] [NumberField M] [Group G] [Finite G]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (H : Subgroup G) (s : ℂ) :
    multiplicity (subfield ρ H) s ≤ multiplicity (subfield ρ ⊥) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    obtain ⟨E, iE, eE, hE, zE⟩ := he H
    obtain ⟨L, iL, eL, hL, zL⟩ := he ⊥
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono bot_le
    obtain ⟨f, hf, hk⟩ := Heilbronn.quotient_ker π hπ (L := L) hL eE hE
    simp only [multiplicity, ite_eq_left hs, ← zE, ← zL]
    exact Heilbronn.aramata e f hf hk (fun he => by simpa [he] using hs.2)
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity

end

/-!
## QuadraticOrders
-/

section

/-! # Monotonicity of zeta orders in a quadratic extension -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

theorem quadratic_fixed {G : Type} [Group G] [Finite G] (ρ : G →* Gal(M/ℚ))
    (hρ : Function.Injective ρ) {I J : Subgroup G} (hle : I ≤ J)
    (hc : 2 * Nat.card I = Nat.card J) (s : ℂ) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ I) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, h⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := h I
    obtain ⟨E, iE, eE, hE, zE⟩ := h J
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono hle
    have h' : (GKrel E L).index = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := E))
      rw [index_degree e, ← index_degree eL, ← index_degree eE, hL, hE,
        Subgroup.index_comap_of_surjective _ hπ, Subgroup.index_comap_of_surjective _ hπ]
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := I))
      rw [← mul_assoc, Subgroup.card_mul_index, ← mul_assoc (Nat.card I) 2,
        mul_comm _ 2, hc, ← mul_assoc, Subgroup.card_mul_index]
    simp only [multiplicity, ite_eq_left hs, ← zL, ← zE]
    exact quadratic e h' (fun he => by simpa [he] using hs.2)
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity

end

/-!
## Equality in the Aramata–Brauer order bound

Attaining the maximal possible average forces all values of the
Heilbronn character to equal its degree. Conversely, constant values
on a subgroup force equality of zeta orders in the corresponding
intermediate field.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

private theorem average_max {ι : Type} [Fintype ι] {f : ι → qbar} {m : ℤ}
    (hb : ∀ i, ‖f i‖ ≤ (m : ℝ))
    (he : (Nat.card ι : qbar) * (m : qbar) = ∑ i, f i) (i : ι) : f i = (m : qbar) := by
  let v (i : ι) := qbar.val (f i)
  have h (i : ι) : (v i).re ≤ (m : ℝ) :=
    (Complex.re_le_norm _).trans (hb i)
  have hs : ∑ i, (v i).re = ∑ _ : ι, (m : ℝ) := by
    rw [← Complex.re_sum, show ∑ i, v i = qbar.val (∑ i, f i) from (map_sum _ _ _).symm, ← he]
    simp [Nat.card_eq_fintype_card]
  have hi := (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp hs i (Finset.mem_univ _)
  have him := Complex.abs_re_eq_norm.mp
    ((Complex.abs_re_le_norm (v i)).antisymm ((hb i).trans (hi ▸ le_abs_self _)))
  apply qbar.val.injective
  rw [map_intCast]
  exact Complex.ext (by simpa [v] using hi) (by simpa [v] using him)

variable {K E L : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] [NumberField L]
    [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]
    {G : Type} [Group G] [Finite G]

omit [ComplexTheory] [Reciprocity] [Thesis.LTheory] in
theorem theta_out [(GKrel K L).Normal] (s : ℂ) (g : GK K) :
    theta K L s (g : GK K ⧸ GKrel K L).out = theta K L s g := by
  unfold theta
  apply Finset.sum_congr rfl
  intro i hi
  have he := (g : GK K ⧸ GKrel K L).out_eq
  have hh := congrArg (i.rep.quotient (GKrel K L) ((mem_spectrum _).mp hi)).character he
  rw [character_quotient, character_quotient] at hh
  rw [← i.character_rep, hh]

theorem saturated (e : K ≤ L) (π : GK K →* G) (hπ : Function.Surjective π)
    (hk : GKrel K L = π.ker) {s : ℂ} (hs : s ≠ 1) (he : zetaOrder K s = zetaOrder L s)
    (g : GK K) : theta K L s g = (zetaOrder L s : qbar) := by
  let := normal π hk
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  have ha := theta_average (K := K) (L := L) s
  rw [he] at ha
  rw [← theta_out]
  exact average_max (fun y : GK K ⧸ GKrel K L => bound e π hπ hk hs y.out) ha _

theorem order_eq [(GKrel K L).Normal] {s : ℂ}
    (ha : ∀ g, theta K L s g = (zetaOrder L s : qbar)) :
    zetaOrder K s = zetaOrder L s := by
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  have he := theta_average (K := K) (L := L) s
  simp only [ha, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at he
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') he

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## ArtinPairing
-/

section

/-! # Recovering an Artin order by pairing with the Heilbronn character -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

section
variable [(GKrel K L).Normal] [Fintype (GK K ⧸ GKrel K L)]

omit [NumberField K] in
private theorem average {A B : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker)
    (hb : GKrel K L ≤ B.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * A.pair B =
    ∑ y : GK K ⧸ GKrel K L, B.character y.out * A.character (y.out)⁻¹ := by
  rw [← pair_quotient _ _ (GKrel K L) ha hb, pair_eq_sum, mul_inv_cancel_left₀]
  · apply Finset.sum_congr rfl
    intro y _
    have he := y.out_eq
    conv_lhs => rw [← he]
    rw [← QuotientGroup.mk_inv, character_quotient, character_quotient]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable [ComplexTheory]

theorem pairing (s : ℂ) {A : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (A.ordL ∅ s : qbar) =
    ∑ y : GK K ⧸ GKrel K L, theta K L s y.out * A.character (y.out)⁻¹ := by
  rw [(isAdditive_ordL ∅ s).decomp _ _ (contains ha), Int.cast_sum, Finset.mul_sum]
  unfold theta
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, ← mul_assoc,
    average ha ((mem_spectrum _).mp hi), ← Irr.character_rep, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## Integral Fourier coefficients on abelian quotients

Pairing the local Heilbronn character with a linear character gives a
nonnegative integer at any point other than the pole. Only the linear
Artin factors enter this assertion.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G H : Type} [Group G] [Group H]

def coeff [Fintype H] (v : H → qbar) (χ : H →* qbar) : qbar :=
  (Nat.card H : qbar)⁻¹ * ∑ x, v x * χ x⁻¹

def Positive (v : G → qbar) : Prop :=
  ∀ {H : Type} [Group H] [Fintype H] (i : H →* G), Function.Injective i →
    ∀ χ : H →* qbar, ∃ n : ℕ, coeff (v ∘ i) χ = n

variable {E L : IntermediateField ℚ ℂ} [NumberField E] [NumberField L]

omit [NumberField E] [NumberField L] in
private theorem quotient_equiv (f : GK E →* H) (hf : Function.Surjective f)
    (hk : GKrel E L = f.ker) [(GKrel E L).Normal] :
    ∃ e : (GK E ⧸ GKrel E L) ≃ H, ∀ y, e y = f y.out := by
  let g := QuotientGroup.lift (GKrel E L) f hk.le
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_one g).mpr
      intro x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rw [QuotientGroup.lift_mk, QuotientGroup.eq_one_iff, hk]
      exact fun h => h
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, rfl⟩
  refine ⟨Equiv.ofBijective g hg, fun y => ?_⟩
  change g y = _
  conv_lhs => rw [← QuotientGroup.out_eq' y]
  rfl

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem quotient_coeff [Fintype H] (f : GK E →* H) (hf : Function.Surjective f)
    (hk : GKrel E L = f.ker) {s : ℂ} (hs : s ≠ 1)
    (v : H → qbar) (he : ∀ x, v (f x) = theta E L s x) (χ : H →* qbar) :
    (∃ n : ℕ, coeff v χ = n) ∧ (χ = 1 → coeff v χ = (zetaOrder E s : qbar)) := by
  let := normal f hk
  let := Fintype.ofFinite (GK E ⧸ GKrel E L)
  obtain ⟨e, heq⟩ := quotient_equiv f hf hk
  have hχ : GKrel E L ≤ (χ.comp f).ker := by
    rw [hk]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  let ψ : GalChar E := ⟨χ.comp f, Subgroup.isOpen_mono hχ isOpen_GKrel⟩
  have ha : GKrel E L ≤ ψ.toArtin.ρ.ker := by
    rw [Char.toArtin_ker]; exact hχ
  have hh : coeff v χ = (ψ.toArtin.ordL ∅ s : qbar) := by
    have hc : (Nat.card (GK E ⧸ GKrel E L) : qbar) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    apply mul_left_cancel₀ hc
    rw [coeff, ← Nat.card_congr e, ← Equiv.sum_comp e, mul_inv_cancel_left₀ hc, pairing s ha]
    apply Finset.sum_congr rfl
    intro x _
    rw [heq, he, ← map_inv, Char.toArtin_character]
    rfl
  refine ⟨⟨(ψ.toArtin.ordL ∅ s).toNat, ?_⟩, fun h => ?_⟩
  · rw [hh, ← Int.cast_natCast, Int.toNat_of_nonneg (char_nonneg ψ hs)]
  · have hψ : ψ = 1 := by
      apply CFT.Char.ext
      intro g
      change χ (f g) = 1
      rw [h]; rfl
    rw [hh, hψ, ord_one]

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## The local character on a finite group of automorphisms

All fixed-field orders are averages of one class function. We also
retain nonnegativity and integrality for every linear character of
every subgroup.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G M : Type} [Group G] [Field M] [NumberField M]

structure Local (ρ : G →* Gal(M/ℚ)) (s : ℂ) (v : G → qbar) : Prop where
  invariant : ∀ ⦃x y⦄, IsConj x y → v x = v y
  positive : Positive v
  fixed : ∀ {H : Type} [Group H] [Fintype H] (i : H →* G), Function.Injective i →
    coeff (v ∘ i) 1 = (multiplicity (subfield ρ i.range) s : qbar)

private theorem descend {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    [ComplexTheory] (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker)
    (s : ℂ) : ∃ v : G → qbar, (∀ g, v (π g) = theta K L s g) ∧
      ∀ ⦃x y⦄, IsConj x y → v x = v y := by
  let := normal π hk
  let v : G → qbar := fun x => theta K L s (Function.surjInv hπ x)
  have he (g : GK K) : v (π g) = theta K L s g := by
    apply Finset.sum_congr rfl
    intro i hi
    let x := Function.surjInv hπ (π g)
    have hx : g⁻¹ * x ∈ GKrel K L := by
      rw [hk, MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, inv_mul_cancel]
    have h := (mem_spectrum _).mp hi hx
    have hh : i.rep.ρ x = i.rep.ρ g := by
      rw [← mul_inv_cancel_left g x, map_mul, MonoidHom.mem_ker.mp h, mul_one]
    rw [← Irr.character_rep, character_apply, character_apply, hh]
  refine ⟨v, he, ?_⟩
  intro x y h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain rfl : y = g*x*g⁻¹ := hg.symm
  obtain ⟨a, rfl⟩ := hπ g
  obtain ⟨b, rfl⟩ := hπ x
  rw [← map_inv, ← map_mul, ← map_mul, he, he]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Irr.character_rep, character_conj]

private theorem lift_subgroup {K E L : IntermediateField ℚ ℂ}
    (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker)
    (e : K ≤ E) {H : Type} [Group H] (i : H →* G) (hi : Function.Injective i)
    (he : GKrel K E = i.range.comap π) :
    ∃ f : GK E →* H, Function.Surjective f ∧ GKrel E L = f.ker ∧
      ∀ x, i (f x) = π (inclusion_GK e x) := by
  let g := (π.comp (inclusion_GK e)).codRestrict i.range (fun x => by
    change inclusion_GK e x ∈ i.range.comap π
    rw [← he]
    exact x.property)
  let f := (MonoidHom.ofInjective hi).symm.toMonoidHom.comp g
  have hf (x : GK E) : i (f x) = π (inclusion_GK e x) :=
    MonoidHom.apply_ofInjective_symm hi (g x)
  refine ⟨f, ?_, ?_, hf⟩
  · intro y
    obtain ⟨x, hx⟩ := hπ (i y)
    have hh : x ∈ GKrel K E := by rw [he, Subgroup.mem_comap, hx]; exact ⟨y, rfl⟩
    exact ⟨⟨x.val, hh⟩, hi ((hf _).trans hx)⟩
  · ext x
    change inclusion_GK e x ∈ GKrel K L ↔ f x = 1
    rw [hk, MonoidHom.mem_ker, ← hf, ← map_one i, hi.eq_iff]

theorem local_exists [Finite G] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (s : ℂ) : ∃ v, Local ρ s v := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := he ⊥
    have hk : GKrel K L = π.ker := hL
    let := normal π hk
    obtain ⟨v, hv, hc⟩ := descend π hπ hk s
    have h {H : Type} [Group H] [Fintype H] (i : H →* G) (hi : Function.Injective i)
        (χ : H →* qbar) : (∃ n : ℕ, coeff (v ∘ i) χ = n) ∧
        (χ = 1 → coeff (v ∘ i) χ = (multiplicity (subfield ρ i.range) s : qbar)) := by
      obtain ⟨E, iE, eE, hE, zE⟩ := he i.range
      have e : E ≤ L := by
        apply (GKrel_le_iff eL).mp
        rw [hL, hE]
        exact Subgroup.comap_mono bot_le
      obtain ⟨f, hf, hk', hh⟩ := lift_subgroup π hπ hk eE i hi hE
      let := normal f hk'
      simp only [multiplicity, ite_eq_left hs, ← zE]
      apply quotient_coeff f hf hk' (fun h => by simpa [h] using hs.2)
      intro x
      rw [Function.comp_apply, hh, hv, restriction eE e]
    exact ⟨v, hc, fun i hi χ => (h i hi χ).1, fun i hi => (h i hi 1).2 rfl⟩
  · refine ⟨0, fun _ _ _ => rfl, ?_, ?_⟩
    · intro H _ _ i _ χ
      exact ⟨0, by simp [coeff]⟩
    · intro H _ _ i _
      simp [coeff, multiplicity, hs]

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## CharacterWeights
-/

section

/-! # Sums of linear character multiplicities and fixed-field orders -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G H X M : Type} [Group G] [Group H] [Group X] [Field M] [NumberField M]

abbrev Dual (H : Type) [Group H] := H →* (↥qbar)ˣ

def weight [Fintype H] (v : H → qbar) (χ : Dual H) : ℤ :=
  if h : ∃ n : ℕ, coeff v ((Units.coeHom qbar).comp χ) = n then h.choose else 0

theorem weight_nonneg [Fintype H] (v : H → qbar) (χ : Dual H) : 0 ≤ weight v χ := by
  unfold weight
  split <;> simp

theorem weight_cast [Fintype H] {v : G → qbar} (hv : Positive v)
    {i : H →* G} (hi : Function.Injective i) (χ : Dual H) :
    (weight (v ∘ i) χ : qbar) = coeff (v ∘ i) ((Units.coeHom qbar).comp χ) := by
  have h := hv i hi ((Units.coeHom qbar).comp χ)
  rw [weight, dite_eq_left h, Int.cast_natCast, ← h.choose_spec]

def common (φ : X →* Dual H) : Subgroup H := ⨅ x, (φ x).ker

theorem mem_common {φ : X →* Dual H} {y : H} :
    y ∈ common φ ↔ ∀ x, φ x y = 1 := by simp [common, Subgroup.mem_iInf]

theorem orthogonal [Fintype X] (φ : X →* Dual H) (y : H) :
    (∑ x, (φ x y⁻¹ : qbar)) = if y ∈ common φ then (Nat.card X : qbar) else 0 := by
  let f : X →* qbar :=
    { toFun := fun x => φ x y⁻¹
      map_one' := by simp
      map_mul' := fun x z => by simp }
  have he : f = 1 ↔ y ∈ common φ := by
    rw [← (common φ).inv_mem_iff, mem_common, DFunLike.ext_iff]
    simp [f]
  change ∑ x, f x = _
  rw [sum_hom_units, Nat.card_eq_fintype_card, he]
  split <;> simp

variable [Fintype H] [Fintype X] {ρ : G →* Gal(M/ℚ)} {s : ℂ} {v : G → qbar}

theorem Local.weight_sum (hv : Local ρ s v) {i : H →* G} (hi : Function.Injective i)
    (φ : X →* Dual H) :
    (Nat.card H : ℤ) * ∑ x, weight (v ∘ i) (φ x) =
    (Nat.card X * Nat.card (common φ) : ℕ) * multiplicity (subfield ρ ((common φ).map i)) s := by
  have hh : (Nat.card H : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : (Nat.card (common φ) : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ha := hv.fixed (i.comp (common φ).subtype) (hi.comp Subtype.val_injective)
  rw [MonoidHom.range_comp, Subgroup.subtype_range] at ha
  apply Int.cast_injective (α := qbar)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_sum, ← ha,
    Nat.cast_mul, mul_assoc]
  simp_rw [weight_cast hv.positive hi, coeff]
  rw [← mul_sum, mul_inv_cancel_left₀ hh, mul_inv_cancel_left₀ hc, sum_comm]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply, mul_one]
  simp_rw [← mul_sum, orthogonal]
  rw [mul_sum]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro y hy
    simp [show y ∉ common φ from fun h => hy ⟨⟨y,h⟩,rfl⟩]
  · intro y
    rw [ite_eq_left y.property, mul_comm]
    rfl

end TruthMines.ZetaMultiplicity.Heilbronn

end

/-!
## Rigidity from a cover by subgroups

If every element is in some subgroup whose fixed field already
attains the full zeta order, then every fixed field attains it.
Containment in the union is essential. Generation alone would not
justify the step for a virtual character.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

open Heilbronn

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]

theorem order_rigidity (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (s : ℂ)
    (h : ∀ g : G, ∃ H : Subgroup G, g ∈ H ∧
      multiplicity (subfield ρ H) s = multiplicity (subfield ρ ⊥) s) (I : Subgroup G) :
    multiplicity (subfield ρ I) s = multiplicity (subfield ρ ⊥) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := he ⊥
    have hk : GKrel K L = π.ker := hL
    let := normal π hk
    have hc : ∀ x : GK K, theta K L s x = (zetaOrder L s : qbar) := by
      intro x
      obtain ⟨H, hg, hz⟩ := h (π x)
      obtain ⟨E, iE, eE, hE, zE⟩ := he H
      have e : E ≤ L := by
        apply (GKrel_le_iff eL).mp
        rw [hL, hE]
        exact Subgroup.comap_mono bot_le
      obtain ⟨f, hf, hker⟩ := quotient_ker π hπ (L := L) hL eE hE
      let := normal f hker
      have hx : x ∈ GKrel K E := by rw [hE]; exact hg
      let y : GK E := ⟨x.val, hx⟩
      change theta K L s (inclusion_GK eE y) = _
      rw [restriction eE e]
      simp only [multiplicity, ite_eq_left hs, ← zE, ← zL] at hz
      exact saturated e f hf hker (fun h => by simpa [h] using hs.2) hz y
    obtain ⟨E, iE, eE, hE, zE⟩ := he I
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono bot_le
    obtain ⟨f, _, hker⟩ := quotient_ker π hπ (L := L) hL eE hE
    let := normal f hker
    simp only [multiplicity, ite_eq_left hs, ← zE, ← zL]
    exact order_eq (fun x => by rw [← restriction eE e]; exact hc _)
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity

end
