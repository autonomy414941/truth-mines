module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite Uniform Product Spaces and the Symmetric Lovász Local Lemma

Self-contained finite-product probability engine and Variable-Model Symmetric Lovász Local Lemma:

* `unifExpect` / `unifProb`: uniform expectation and probability on a finite product space
  `Π i : ι, Ω i` of nonempty finite coordinate spaces.
* `DependsOnCoords S E`: coordinate-support locality of an event `E : (Π i : ι, Ω i) → Prop`.
* `unifProb_and_eq_mul_of_disjoint`: exact independence of events with disjoint coordinate
  supports, proved via the coordinate-splitting equivalence `piSplitEquiv` and Fubini summation.
* `unifProb_forall_not_pos_of_symmetric_lll` and `exists_avoiding_of_symmetric_lll`: the Erdős–Lovász
  (1975) Symmetric Local Lemma (`p < 1` and `4 * p * d ≤ 1`) for finite families of coordinate-local
  bad events.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.ProbabilisticCombinatorics

open Finset
open scoped Classical

section ProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Uniform expectation of a real-valued random variable `X` on `Π i : ι, Ω i`. -/
noncomputable def unifExpect (X : (Π i : ι, Ω i) → ℝ) : ℝ :=
  (∑ ω : Π i : ι, Ω i, X ω) / (Fintype.card (Π i : ι, Ω i) : ℝ)

/-- Uniform probability of an event `E` on the finite product space `Π i : ι, Ω i`. -/
noncomputable def unifProb (E : (Π i : ι, Ω i) → Prop) : ℝ :=
  unifExpect (fun ω => if E ω then 1 else 0)

lemma card_pi_pos [∀ i, Nonempty (Ω i)] : 0 < Fintype.card (Π i : ι, Ω i) :=
  Fintype.card_pos

lemma card_pi_pos_real [∀ i, Nonempty (Ω i)] : (0 : ℝ) < (Fintype.card (Π i : ι, Ω i) : ℝ) :=
  Nat.cast_pos.mpr card_pi_pos

lemma unifExpect_const [∀ i, Nonempty (Ω i)] (c : ℝ) :
    unifExpect (fun _ : Π i : ι, Ω i => c) = c := by
  unfold unifExpect
  have hsum : (∑ _ω : Π i : ι, Ω i, c) = (Fintype.card (Π i : ι, Ω i) : ℝ) * c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ c (ne_of_gt (card_pi_pos_real (Ω := Ω)))]

lemma unifExpect_add (X Y : (Π i : ι, Ω i) → ℝ) :
    unifExpect (fun ω => X ω + Y ω) = unifExpect X + unifExpect Y := by
  unfold unifExpect
  rw [Finset.sum_add_distrib, add_div]

lemma unifExpect_sub (X Y : (Π i : ι, Ω i) → ℝ) :
    unifExpect (fun ω => X ω - Y ω) = unifExpect X - unifExpect Y := by
  unfold unifExpect
  rw [Finset.sum_sub_distrib, sub_div]

lemma unifExpect_smul (c : ℝ) (X : (Π i : ι, Ω i) → ℝ) :
    unifExpect (fun ω => c * X ω) = c * unifExpect X := by
  unfold unifExpect
  rw [← Finset.mul_sum Finset.univ X c, mul_div_assoc]

lemma unifExpect_sum {α : Type*} (s : Finset α) (X : α → (Π i : ι, Ω i) → ℝ) :
    unifExpect (fun ω => ∑ a ∈ s, X a ω) = ∑ a ∈ s, unifExpect (X a) := by
  unfold unifExpect
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_comm, ← Finset.sum_mul]

lemma unifExpect_mono {X Y : (Π i : ι, Ω i) → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    unifExpect X ≤ unifExpect Y := by
  unfold unifExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma unifExpect_congr {X Y : (Π i : ι, Ω i) → ℝ} (h : ∀ ω, X ω = Y ω) :
    unifExpect X = unifExpect Y :=
  le_antisymm (unifExpect_mono fun ω => le_of_eq (h ω)) (unifExpect_mono fun ω => le_of_eq (h ω).symm)

lemma unifExpect_nonneg {X : (Π i : ι, Ω i) → ℝ} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ unifExpect X := by
  unfold unifExpect
  have hsum : 0 ≤ ∑ ω : Π i : ι, Ω i, X ω := Finset.sum_nonneg fun ω _ => h ω
  positivity

lemma abs_unifExpect_le (X : (Π i : ι, Ω i) → ℝ) :
    |unifExpect X| ≤ unifExpect (fun ω => |X ω|) := by
  unfold unifExpect
  have hc : (0 : ℝ) ≤ (Fintype.card (Π i : ι, Ω i) : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs X Finset.univ) hc

lemma unifExpect_indicator (E : (Π i : ι, Ω i) → Prop) :
    unifExpect (fun ω => if E ω then (1 : ℝ) else 0) = unifProb E :=
  rfl

lemma unifProb_eq_card_filter_div (E : (Π i : ι, Ω i) → Prop) (inst : DecidablePred E) :
    unifProb E = ((@Finset.filter _ E inst Finset.univ).card : ℝ) /
      (Fintype.card (Π i : ι, Ω i) : ℝ) := by
  let _ : DecidablePred E := inst
  unfold unifProb unifExpect
  congr 1
  calc
    (∑ ω : Π i : ι, Ω i, @ite _ (E ω) (Classical.propDecidable (E ω)) (1 : ℝ) 0)
        = ∑ ω : Π i : ι, Ω i, @ite _ (E ω) (inst ω) (1 : ℝ) 0 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : E ω <;> simp [h]
    _ = ((@Finset.filter _ E inst Finset.univ).card : ℝ) := by
          simp [Finset.sum_boole]

lemma unifProb_nonneg (E : (Π i : ι, Ω i) → Prop) : 0 ≤ unifProb E :=
  unifExpect_nonneg fun ω => by by_cases h : E ω <;> simp [h]

lemma unifProb_le_one [∀ i, Nonempty (Ω i)] (E : (Π i : ι, Ω i) → Prop) :
    unifProb E ≤ 1 := by
  rw [← unifExpect_const (Ω := Ω) 1]
  exact unifExpect_mono fun ω => by by_cases h : E ω <;> simp [h]

lemma unifProb_mono {E F : (Π i : ι, Ω i) → Prop} (h : ∀ ω, E ω → F ω) :
    unifProb E ≤ unifProb F := by
  apply unifExpect_mono
  intro ω
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · by_cases hF : F ω <;> simp [hE, hF]

lemma unifProb_congr {E F : (Π i : ι, Ω i) → Prop} (h : ∀ ω, E ω ↔ F ω) :
    unifProb E = unifProb F :=
  le_antisymm (unifProb_mono fun ω => (h ω).mp) (unifProb_mono fun ω => (h ω).mpr)

lemma unifProb_true [∀ i, Nonempty (Ω i)] : unifProb (fun _ : Π i : ι, Ω i => True) = 1 := by
  simpa [unifProb] using unifExpect_const (Ω := Ω) 1

lemma unifProb_false : unifProb (fun _ : Π i : ι, Ω i => False) = 0 := by
  unfold unifProb unifExpect
  simp

lemma unifProb_add_compl [∀ i, Nonempty (Ω i)] (E : (Π i : ι, Ω i) → Prop) :
    unifProb E + unifProb (fun ω => ¬ E ω) = 1 := by
  unfold unifProb
  rw [← unifExpect_add]
  refine Eq.trans (unifExpect_congr fun ω => ?_) (unifExpect_const (Ω := Ω) 1)
  by_cases h : E ω <;> simp [h]

lemma unifProb_not [∀ i, Nonempty (Ω i)] (E : (Π i : ι, Ω i) → Prop) :
    unifProb (fun ω => ¬ E ω) = 1 - unifProb E := by
  linarith [unifProb_add_compl (Ω := Ω) E]

lemma unifProb_and_add_and_not (E F : (Π i : ι, Ω i) → Prop) :
    unifProb (fun ω => E ω ∧ F ω) + unifProb (fun ω => E ω ∧ ¬ F ω) = unifProb E := by
  unfold unifProb
  rw [← unifExpect_add]
  apply unifExpect_congr
  intro ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

lemma unifProb_or_le (E F : (Π i : ι, Ω i) → Prop) :
    unifProb (fun ω => E ω ∨ F ω) ≤ unifProb E + unifProb F := by
  unfold unifProb
  rw [← unifExpect_add]
  apply unifExpect_mono
  intro ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

lemma unifProb_biUnion_le {α : Type*} (s : Finset α) (E : α → (Π i : ι, Ω i) → Prop) :
    unifProb (fun ω => ∃ a ∈ s, E a ω) ≤ ∑ a ∈ s, unifProb (E a) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using le_of_eq (unifProb_false (Ω := Ω))
  | cons a s ha ih =>
    have heq : unifProb (fun ω => ∃ b ∈ Finset.cons a s ha, E b ω) =
        unifProb (fun ω => E a ω ∨ ∃ b ∈ s, E b ω) := by
      apply unifProb_congr
      intro ω
      simp
    have hor := unifProb_or_le (E a) (fun ω => ∃ b ∈ s, E b ω)
    rw [heq, Finset.sum_cons]
    linarith

lemma exists_of_unifProb_pos {E : (Π i : ι, Ω i) → Prop} (h : 0 < unifProb E) :
    ∃ ω : Π i : ι, Ω i, E ω := by
  by_contra hno
  have heq : unifProb E = unifProb (fun _ : Π i : ι, Ω i => False) := by
    apply unifProb_congr
    intro ω
    exact ⟨fun hE => hno ⟨ω, hE⟩, False.elim⟩
  rw [heq, unifProb_false (Ω := Ω)] at h
  linarith

/-- Markov's inequality on a finite uniform product space. -/
lemma unifProb_ge_le_unifExpect_div {X : (Π i : ι, Ω i) → ℝ} {a : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (ha : 0 < a) :
    unifProb (fun ω => a ≤ X ω) ≤ unifExpect X / a := by
  rw [le_div_iff₀ ha, mul_comm]
  calc
    a * unifProb (fun ω => a ≤ X ω)
        = unifExpect (fun ω => a * (if a ≤ X ω then (1 : ℝ) else 0)) := by
          rw [unifExpect_smul, unifExpect_indicator]
    _ ≤ unifExpect X := by
          apply unifExpect_mono
          intro ω
          split_ifs with h
          · simpa using h
          · simpa using hX ω

end ProductSpace

section CoordinateLocality

/-- An event `E` on `Π i : ι, Ω i` depends only on coordinates in `S : Finset ι` if changing
coordinates outside `S` preserves truth of `E`. -/
def DependsOnCoords {ι : Type*} {Ω : ι → Type*} (S : Finset ι)
    (E : (Π i : ι, Ω i) → Prop) : Prop :=
  ∀ ω₁ ω₂ : Π i : ι, Ω i, (∀ i ∈ S, ω₁ i = ω₂ i) → (E ω₁ ↔ E ω₂)

lemma DependsOnCoords.mono {ι : Type*} {Ω : ι → Type*} {S T : Finset ι}
    {E : (Π i : ι, Ω i) → Prop} (h : DependsOnCoords S E) (hST : S ⊆ T) :
    DependsOnCoords T E :=
  fun ω₁ ω₂ hω => h ω₁ ω₂ fun i hi => hω i (hST hi)

lemma DependsOnCoords.not {ι : Type*} {Ω : ι → Type*} {S : Finset ι}
    {E : (Π i : ι, Ω i) → Prop} (h : DependsOnCoords S E) :
    DependsOnCoords S (fun ω => ¬ E ω) :=
  fun ω₁ ω₂ hω => not_congr (h ω₁ ω₂ hω)

lemma DependsOnCoords.and {ι : Type*} {Ω : ι → Type*} {S : Finset ι}
    {E F : (Π i : ι, Ω i) → Prop} (hE : DependsOnCoords S E) (hF : DependsOnCoords S F) :
    DependsOnCoords S (fun ω => E ω ∧ F ω) :=
  fun ω₁ ω₂ hω => and_congr (hE ω₁ ω₂ hω) (hF ω₁ ω₂ hω)

lemma DependsOnCoords.forall_finset {ι α : Type*} {Ω : ι → Type*} {S : Finset ι} (s : Finset α)
    {E : α → (Π i : ι, Ω i) → Prop} (h : ∀ a ∈ s, DependsOnCoords S (E a)) :
    DependsOnCoords S (fun ω => ∀ a ∈ s, E a ω) :=
  fun ω₁ ω₂ hω => forall₂_congr fun a ha => h a ha ω₁ ω₂ hω

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Coordinate-splitting equivalence partitioning `Π i : ι, Ω i` along `S : Finset ι`. -/
def piSplitEquiv (S : Finset ι) :
    (Π i : ι, Ω i) ≃ (Π i : {i // i ∈ S}, Ω i.1) × (Π i : {i // i ∉ S}, Ω i.1) where
  toFun ω := (fun i => ω i.1, fun i => ω i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv ω := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext ⟨i, h⟩ <;> simp [h]

/-- Two events depending on disjoint coordinate sets are independent under `unifProb`. -/
theorem unifProb_and_eq_mul_of_disjoint [∀ i, Nonempty (Ω i)]
    {S T : Finset ι} {E F : (Π i : ι, Ω i) → Prop}
    (hE : DependsOnCoords S E) (hF : DependsOnCoords T F) (hdisj : Disjoint S T) :
    unifProb (fun ω => E ω ∧ F ω) = unifProb E * unifProb F := by
  have hF' : DependsOnCoords (Finset.univ \ S) F := by
    apply hF.mono
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hdisj hi⟩
  let ω₀ : Π i : ι, Ω i := fun i => Classical.arbitrary (Ω i)
  let e := piSplitEquiv (Ω := Ω) S
  let f : (Π i : {i // i ∈ S}, Ω i.1) → ℝ :=
    fun u => if E (e.symm (u, fun i => ω₀ i.1)) then 1 else 0
  let g : (Π i : {i // i ∉ S}, Ω i.1) → ℝ :=
    fun v => if F (e.symm (fun i => ω₀ i.1, v)) then 1 else 0
  have hE_eq : ∀ u v, (if E (e.symm (u, v)) then (1 : ℝ) else 0) = f u := by
    intro u v
    have hiff : E (e.symm (u, v)) ↔ E (e.symm (u, fun i => ω₀ i.1)) := by
      apply hE
      intro i hi
      simp [e, piSplitEquiv, hi]
    by_cases h1 : E (e.symm (u, v))
    · have h2 := hiff.mp h1; simp [f, h1, h2]
    · have h2 : ¬ E (e.symm (u, fun i => ω₀ i.1)) := fun hc => h1 (hiff.mpr hc)
      simp [f, h1, h2]
  have hF_eq : ∀ u v, (if F (e.symm (u, v)) then (1 : ℝ) else 0) = g v := by
    intro u v
    have hiff : F (e.symm (u, v)) ↔ F (e.symm (fun i => ω₀ i.1, v)) := by
      apply hF'
      intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [e, piSplitEquiv, hiS]
    by_cases h1 : F (e.symm (u, v))
    · have h2 := hiff.mp h1; simp [g, h1, h2]
    · have h2 : ¬ F (e.symm (fun i => ω₀ i.1, v)) := fun hc => h1 (hiff.mpr hc)
      simp [g, h1, h2]
  have hEF_eq : ∀ u v, (if E (e.symm (u, v)) ∧ F (e.symm (u, v)) then (1 : ℝ) else 0) =
      f u * g v := by
    intro u v
    rw [← hE_eq u v, ← hF_eq u v]
    by_cases h1 : E (e.symm (u, v)) <;> by_cases h2 : F (e.symm (u, v)) <;> simp [h1, h2]
  let cU : ℝ := (Fintype.card (Π i : {i // i ∈ S}, Ω i.1) : ℝ)
  let cV : ℝ := (Fintype.card (Π i : {i // i ∉ S}, Ω i.1) : ℝ)
  have hcard : (Fintype.card (Π i : ι, Ω i) : ℝ) = cU * cV := by
    have hc : Fintype.card (Π i : ι, Ω i) =
        Fintype.card (Π i : {i // i ∈ S}, Ω i.1) *
        Fintype.card (Π i : {i // i ∉ S}, Ω i.1) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    unfold cU cV
    exact_mod_cast hc
  have hsum_EF : (∑ ω : Π i : ι, Ω i, if E ω ∧ F ω then (1 : ℝ) else 0) =
      (∑ u, f u) * (∑ v, g v) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hEF_eq, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_E : (∑ ω : Π i : ι, Ω i, if E ω then (1 : ℝ) else 0) = (∑ u, f u) * cV := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hE_eq]
    have hv : ∀ u, (∑ _v : (Π i : {i // i ∉ S}, Ω i.1), f u) = f u * cV := by
      intro u
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp_rw [hv, ← Finset.sum_mul]
  have hsum_F : (∑ ω : Π i : ι, Ω i, if F ω then (1 : ℝ) else 0) = cU * (∑ v, g v) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hF_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcU_ne : cU ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hcV_ne : cV ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  unfold unifProb unifExpect
  have h1 : (∑ ω : Π i : ι, Ω i,
      (fun ω => @ite ℝ ((fun ω => E ω ∧ F ω) ω)
        (Classical.propDecidable ((fun ω => E ω ∧ F ω) ω)) 1 0) ω) /
      (Fintype.card (Π i : ι, Ω i) : ℝ) = ((∑ u, f u) * ∑ v, g v) / (cU * cV) := by
    rw [hcard]
    congr 1
    rw [← hsum_EF]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hEω : E ω <;> by_cases hFω : F ω <;> simp [hEω, hFω]
  have h2 : (∑ ω : Π i : ι, Ω i, (fun ω => if E ω then (1 : ℝ) else 0) ω) /
      (Fintype.card (Π i : ι, Ω i) : ℝ) = ((∑ u, f u) * cV) / (cU * cV) := by
    rw [hcard, ← hsum_E]
  have h3 : (∑ ω : Π i : ι, Ω i, (fun ω => if F ω then (1 : ℝ) else 0) ω) /
      (Fintype.card (Π i : ι, Ω i) : ℝ) = (cU * ∑ v, g v) / (cU * cV) := by
    rw [hcard, ← hsum_F]
  refine Eq.trans h1 (Eq.trans ?_ (congrArg₂ (· * ·) h2.symm h3.symm))
  field_simp [hcU_ne, hcV_ne]

end CoordinateLocality

section LovaszLocalLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

private lemma bernoulli_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ d : ℕ, 1 - (d : ℝ) * x ≤ (1 - x) ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := bernoulli_one_sub_pow hx0 hx1 d
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (d : ℝ) * x) * (1 - x) ≤ (1 - x) ^ d * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hpow : (1 - x) ^ (d + 1) = (1 - x) ^ d * (1 - x) := pow_succ (1 - x) d
    have hlin : 1 - ((d + 1 : ℕ) : ℝ) * x ≤ (1 - (d : ℝ) * x) * (1 - x) := by
      push_cast
      have hdx2 : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
      linarith [show (1 - (d : ℝ) * x) * (1 - x) = 1 - ((d : ℝ) + 1) * x + (d : ℝ) * x ^ 2 by ring]
    exact le_trans hlin (hpow ▸ hmul)

private lemma finset_prod_le_one_real {α : Type*} (u : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ u, 0 ≤ f a) (hf1 : ∀ a ∈ u, f a ≤ 1) :
    ∏ a ∈ u, f a ≤ 1 := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u hau ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a u)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_cons_self a u)
    have hu0 : 0 ≤ ∏ b ∈ u, f b := Finset.prod_nonneg fun b hb => hf0 b (Finset.mem_cons_of_mem hb)
    have hu1 : ∏ b ∈ u, f b ≤ 1 := ih (fun b hb => hf0 b (Finset.mem_cons_of_mem hb))
      (fun b hb => hf1 b (Finset.mem_cons_of_mem hb))
    calc
      f a * ∏ b ∈ u, f b ≤ 1 * 1 := mul_le_mul ha1 hu1 hu0 zero_le_one
      _ = 1 := one_mul 1

private lemma finset_prod_le_of_subset_le_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ a ∈ t, 0 ≤ f a) (hf1 : ∀ a ∈ t, f a ≤ 1) :
    ∏ a ∈ t, f a ≤ ∏ a ∈ s, f a := by
  have hsplit : (∏ a ∈ t \ s, f a) * ∏ a ∈ s, f a = ∏ a ∈ t, f a :=
    Finset.prod_sdiff hst
  rw [← hsplit]
  have hs_nn : 0 ≤ ∏ a ∈ s, f a := Finset.prod_nonneg fun a ha => hf0 a (hst ha)
  have hdiff_le : ∏ a ∈ t \ s, f a ≤ 1 :=
    finset_prod_le_one_real (t \ s) f (fun a ha => hf0 a (Finset.mem_sdiff.mp ha).1)
      (fun a ha => hf1 a (Finset.mem_sdiff.mp ha).1)
  calc
    (∏ a ∈ t \ s, f a) * (∏ a ∈ s, f a) ≤ 1 * (∏ a ∈ s, f a) :=
      mul_le_mul_of_nonneg_right hdiff_le hs_nn
    _ = ∏ a ∈ s, f a := one_mul _

/-- Core Asymmetric/General Lovász Local Lemma for coordinate-local events on `Π i : ι, Ω i`:
if there exist `x : B → ℝ` with `0 ≤ x b < 1` and
`unifProb (A a) ≤ x a * ∏ b ∈ N(a), (1 - x b)` where `N(a)` is the set of `b ≠ a` whose
coordinate support intersects `supp a`, then `0 < unifProb (∀ b, ¬ A b)`. -/
theorem unifProb_forall_not_pos_of_general_lll {B : Type*} [Fintype B] [DecidableEq B]
    (A : B → (Π i : ι, Ω i) → Prop) (supp : B → Finset ι) (x : B → ℝ)
    (hsupp : ∀ b, DependsOnCoords (supp b) (A b))
    (hx0 : ∀ b, 0 ≤ x b) (hx1 : ∀ b, x b < 1)
    (hbound : ∀ a : B,
      unifProb (A a) ≤
        x a * ∏ b ∈ Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b)), (1 - x b)) :
    0 < unifProb (fun ω => ∀ b : B, ¬ A b ω) := by
  let avoid (S : Finset B) (ω : Π i : ι, Ω i) : Prop := ∀ b ∈ S, ¬ A b ω
  have hmain : ∀ n : ℕ, ∀ S : Finset B, S.card = n →
      0 < unifProb (avoid S) ∧
      ∀ a : B, a ∉ S →
        unifProb (fun ω => A a ω ∧ avoid S ω) ≤ x a * unifProb (avoid S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      have hpos : 0 < unifProb (avoid S) := by
        rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, haS⟩
        · have heq : unifProb (avoid ∅) = unifProb (fun _ : Π i : ι, Ω i => True) := by
            apply unifProb_congr; intro ω; simp [avoid]
          rw [heq, unifProb_true (Ω := Ω)]
          norm_num
        · let S' := S.erase a
          have hS'card : S'.card < n := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem haS
          have ⟨hpos', hstep'⟩ := ih S'.card hS'card S' rfl
          have haS' : a ∉ S' := Finset.notMem_erase a S
          have hsplit : unifProb (avoid S') =
              unifProb (fun ω => avoid S' ω ∧ A a ω) +
              unifProb (fun ω => avoid S' ω ∧ ¬ A a ω) :=
            (unifProb_and_add_and_not (avoid S') (A a)).symm
          have h1 : unifProb (fun ω => avoid S' ω ∧ A a ω) =
              unifProb (fun ω => A a ω ∧ avoid S' ω) :=
            unifProb_congr fun ω => and_comm
          have h2 : unifProb (fun ω => avoid S' ω ∧ ¬ A a ω) = unifProb (avoid S) := by
            apply unifProb_congr
            intro ω
            constructor
            · rintro ⟨hS', hna⟩ b hb
              by_cases hba : b = a
              · subst hba; exact hna
              · exact hS' b (Finset.mem_erase.mpr ⟨hba, hb⟩)
            · intro hS
              exact ⟨fun b hb => hS b (Finset.mem_of_mem_erase hb), hS a haS⟩
          have hle := hstep' a haS'
          have h1mx : 0 < 1 - x a := sub_pos.mpr (hx1 a)
          have hmul : 0 < (1 - x a) * unifProb (avoid S') := mul_pos h1mx hpos'
          linarith
      refine ⟨hpos, ?_⟩
      intro a haS
      let S₁ := S.filter (fun b => ¬ Disjoint (supp a) (supp b))
      let S₂ := S.filter (fun b => Disjoint (supp a) (supp b))
      have hnum_le : unifProb (fun ω => A a ω ∧ avoid S ω) ≤
          unifProb (fun ω => A a ω ∧ avoid S₂ ω) := by
        apply unifProb_mono
        rintro ω ⟨ha, hS⟩
        exact ⟨ha, fun b hb => hS b (Finset.mem_of_mem_filter b hb)⟩
      have hS₂_dep : DependsOnCoords (Finset.univ \ supp a) (avoid S₂) := by
        apply DependsOnCoords.forall_finset
        intro b hb
        apply (hsupp b).not.mono
        intro i hi
        have hdisj : Disjoint (supp a) (supp b) := (Finset.mem_filter.mp hb).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hdisj hi⟩
      have hindep : unifProb (fun ω => A a ω ∧ avoid S₂ ω) =
          unifProb (A a) * unifProb (avoid S₂) :=
        unifProb_and_eq_mul_of_disjoint (hsupp a) hS₂_dep disjoint_sdiff_self_right
      have hdenom : ∀ T : Finset B, T ⊆ S₁ →
          (∏ b ∈ T, (1 - x b)) * unifProb (avoid S₂) ≤ unifProb (avoid (T ∪ S₂)) := by
        intro T
        induction T using Finset.cons_induction with
        | empty =>
          intro _
          simp
        | cons b T hbT ihT =>
          intro hTS₁
          have hT_sub : T ⊆ S₁ := fun c hc => hTS₁ (Finset.mem_cons_of_mem hc)
          have hbS₁ : b ∈ S₁ := hTS₁ (Finset.mem_cons_self b T)
          have hb_ndisj : ¬ Disjoint (supp a) (supp b) := (Finset.mem_filter.mp hbS₁).2
          have hbS₂ : b ∉ S₂ := by
            intro hb2
            exact hb_ndisj (Finset.mem_filter.mp hb2).2
          have hb_notin : b ∉ T ∪ S₂ := Finset.notMem_union.mpr ⟨hbT, hbS₂⟩
          have hTU_sub : T ∪ S₂ ⊂ S := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨b, (Finset.mem_filter.mp hbS₁).1, hb_notin⟩
            · intro c hc
              rcases Finset.mem_union.mp hc with hcT | hc2
              · exact (Finset.mem_filter.mp (hT_sub hcT)).1
              · exact (Finset.mem_filter.mp hc2).1
          have hTU_lt : (T ∪ S₂).card < n := by
            rw [← hScard]
            exact Finset.card_lt_card hTU_sub
          have ⟨_, hstep_b⟩ := ih (T ∪ S₂).card hTU_lt (T ∪ S₂) rfl
          have hle_b := hstep_b b hb_notin
          have hsplit_b : unifProb (avoid (T ∪ S₂)) =
              unifProb (fun ω => avoid (T ∪ S₂) ω ∧ A b ω) +
              unifProb (fun ω => avoid (T ∪ S₂) ω ∧ ¬ A b ω) :=
            (unifProb_and_add_and_not (avoid (T ∪ S₂)) (A b)).symm
          have hcomm_b : unifProb (fun ω => avoid (T ∪ S₂) ω ∧ A b ω) =
              unifProb (fun ω => A b ω ∧ avoid (T ∪ S₂) ω) :=
            unifProb_congr fun ω => and_comm
          have hins_b : unifProb (fun ω => avoid (T ∪ S₂) ω ∧ ¬ A b ω) =
              unifProb (avoid (Finset.cons b T hbT ∪ S₂)) := by
            apply unifProb_congr
            intro ω
            constructor
            · rintro ⟨hTU, hnb⟩ c hc
              rcases Finset.mem_union.mp hc with hc1 | hc2
              · rcases Finset.mem_cons.mp hc1 with rfl | hcT
                · exact hnb
                · exact hTU c (Finset.mem_union_left S₂ hcT)
              · exact hTU c (Finset.mem_union_right T hc2)
            · intro hall
              refine ⟨fun c hc => ?_, hall b (Finset.mem_union_left S₂ (Finset.mem_cons_self b T))⟩
              rcases Finset.mem_union.mp hc with hcT | hc2
              · exact hall c (Finset.mem_union_left S₂ (Finset.mem_cons_of_mem hcT))
              · exact hall c (Finset.mem_union_right _ hc2)
          have hstep_ge : (1 - x b) * unifProb (avoid (T ∪ S₂)) ≤
              unifProb (avoid (Finset.cons b T hbT ∪ S₂)) := by
            linarith
          have ih_val := ihT hT_sub
          rw [Finset.prod_cons, mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left ih_val (sub_nonneg.mpr (le_of_lt (hx1 b)))) hstep_ge
      have hS_union : S₁ ∪ S₂ = S := by
        ext b
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdenom_S : (∏ b ∈ S₁, (1 - x b)) * unifProb (avoid S₂) ≤ unifProb (avoid S) := by
        simpa [hS_union] using hdenom S₁ (Finset.Subset.refl S₁)
      have hS₁_sub : S₁ ⊆ Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b)) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbS, hnd⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_, hnd⟩
        rintro rfl
        exact haS hbS
      have hprod_le :
          ∏ b ∈ Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b)), (1 - x b) ≤
            ∏ b ∈ S₁, (1 - x b) :=
        finset_prod_le_of_subset_le_one hS₁_sub
          (fun b _ => sub_nonneg.mpr (le_of_lt (hx1 b)))
          (fun b _ => sub_le_self 1 (hx0 b))
      calc
        unifProb (fun ω => A a ω ∧ avoid S ω)
            ≤ unifProb (A a) * unifProb (avoid S₂) := by linarith [hnum_le, hindep]
        _ ≤ (x a * ∏ b ∈ Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b)), (1 - x b)) *
              unifProb (avoid S₂) :=
              mul_le_mul_of_nonneg_right (hbound a) (unifProb_nonneg _)
        _ ≤ (x a * ∏ b ∈ S₁, (1 - x b)) * unifProb (avoid S₂) := by
              apply mul_le_mul_of_nonneg_right _ (unifProb_nonneg _)
              exact mul_le_mul_of_nonneg_left hprod_le (hx0 a)
        _ = x a * ((∏ b ∈ S₁, (1 - x b)) * unifProb (avoid S₂)) := by ring
        _ ≤ x a * unifProb (avoid S) :=
              mul_le_mul_of_nonneg_left hdenom_S (hx0 a)
  have hUniv := (hmain (Finset.univ : Finset B).card Finset.univ rfl).1
  have heq : unifProb (avoid Finset.univ) = unifProb (fun ω => ∀ b : B, ¬ A b ω) := by
    apply unifProb_congr
    intro ω
    simp [avoid]
  rwa [← heq]

/-- **Symmetric Lovász Local Lemma** (`4 * p * d ≤ 1`, `p < 1`) for coordinate-local events on a
finite uniform product space `Π i : ι, Ω i`. -/
theorem unifProb_forall_not_pos_of_symmetric_lll {B : Type*} [Fintype B] [DecidableEq B]
    (A : B → (Π i : ι, Ω i) → Prop) (supp : B → Finset ι) (p : ℝ) (d : ℕ)
    (hsupp : ∀ b, DependsOnCoords (supp b) (A b))
    (hp_prob : ∀ b, unifProb (A b) ≤ p)
    (hdeg : ∀ a : B,
      (Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b))).card ≤ d)
    (hp_lt : p < 1) (hlll : 4 * p * (d : ℝ) ≤ 1) :
    0 < unifProb (fun ω => ∀ b : B, ¬ A b ω) := by
  by_cases hd : d = 0
  · subst hd
    let p' : ℝ := max p 0
    have hp'0 : 0 ≤ p' := le_max_right p 0
    have hp'1 : p' < 1 := max_lt hp_lt zero_lt_one
    apply unifProb_forall_not_pos_of_general_lll A supp (fun _ => p') hsupp
      (fun _ => hp'0) (fun _ => hp'1)
    intro a
    have hemp : Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdeg a))
    rw [hemp, Finset.prod_empty, mul_one]
    exact le_trans (hp_prob a) (le_max_left p 0)
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let x₀ : ℝ := 1 / (2 * (d : ℝ))
    have hx₀_nn : 0 ≤ x₀ := by unfold x₀; positivity
    have hx₀_lt : x₀ < 1 := by
      unfold x₀
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
      linarith
    apply unifProb_forall_not_pos_of_general_lll A supp (fun _ => x₀) hsupp
      (fun _ => hx₀_nn) (fun _ => hx₀_lt)
    intro a
    let Na := Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b))
    have hNa : Na.card ≤ d := hdeg a
    have hpow_mono : (1 - x₀) ^ d ≤ (1 - x₀) ^ Na.card :=
      pow_le_pow_of_le_one (sub_nonneg.mpr (le_of_lt hx₀_lt)) (sub_le_self 1 hx₀_nn) hNa
    have hbern : 1 - (d : ℝ) * x₀ ≤ (1 - x₀) ^ d :=
      bernoulli_one_sub_pow hx₀_nn (le_of_lt hx₀_lt) d
    have hdx₀ : (d : ℝ) * x₀ = 1 / 2 := by
      unfold x₀
      field_simp [ne_of_gt hd_real_pos]
    have hhalf : (1 : ℝ) / 2 ≤ (1 - x₀) ^ Na.card := by linarith
    have hp_le : p ≤ 1 / (4 * (d : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hx₀_half : x₀ * (1 / 2) = 1 / (4 * (d : ℝ)) := by
      unfold x₀; ring
    calc
      unifProb (A a) ≤ p := hp_prob a
      _ ≤ 1 / (4 * (d : ℝ)) := hp_le
      _ = x₀ * (1 / 2) := hx₀_half.symm
      _ ≤ x₀ * (1 - x₀) ^ Na.card := mul_le_mul_of_nonneg_left hhalf hx₀_nn
      _ = x₀ * ∏ _b ∈ Na, (1 - x₀) := by rw [Finset.prod_const]

/-- Existential form of the Symmetric Lovász Local Lemma (`4 * p * d ≤ 1`, `p < 1`). -/
theorem exists_avoiding_of_symmetric_lll {B : Type*} [Fintype B] [DecidableEq B]
    (A : B → (Π i : ι, Ω i) → Prop) (supp : B → Finset ι) (p : ℝ) (d : ℕ)
    (hsupp : ∀ b, DependsOnCoords (supp b) (A b))
    (hp_prob : ∀ b, unifProb (A b) ≤ p)
    (hdeg : ∀ a : B,
      (Finset.univ.filter (fun b => b ≠ a ∧ ¬ Disjoint (supp a) (supp b))).card ≤ d)
    (hp_lt : p < 1) (hlll : 4 * p * (d : ℝ) ≤ 1) :
    ∃ ω : Π i : ι, Ω i, ∀ b : B, ¬ A b ω :=
  exists_of_unifProb_pos
    (unifProb_forall_not_pos_of_symmetric_lll A supp p d hsupp hp_prob hdeg hp_lt hlll)

end LovaszLocalLemma

end TruthMines.Core.Combinatorics.ProbabilisticCombinatorics
