module

public import TruthMines.Results.ConvolutionCircuits.Statement
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Ring

/-!
Clip a finite measure at its d-th largest entry. The part below the cap is
diffuse, and all excess lies on fewer than d points. Retain at most one
new diffuse measure per gate. Its contexts can be added across all uses.
-/

noncomputable section

namespace TruthMines.Results.ConvolutionCircuits

open scoped NNReal Pointwise
open AddMonoidAlgebra

variable {G : Type} {d : ℕ}

private theorem width_add (a b : Weights G) :
    width (a + b) ≤ width a + width b := by
  classical
  unfold width
  rw [coeff_add]
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

private theorem width_mul [AddCommMonoid G] (a b : Weights G) :
    width (a * b) ≤ width a * width b := by
  classical
  exact (Finset.card_le_card (support_coeff_mul_subset a b)).trans Finset.card_add_le

private theorem width_zero : width (0 : Weights G) = 0 := by simp [width]

variable [Fintype G]

/-- Choose the largest coefficient with at least d entries above or at it. -/
private theorem threshold (p : Weights G) (h : d < width p) :
    ∃ t : ℝ≥0, d ≤ (Finset.univ.filter (fun x => t ≤ p.coeff x)).card ∧
      (Finset.univ.filter (fun x => t < p.coeff x)).card ≤ d := by
  let B := Finset.univ.filter (fun x =>
    d ≤ (Finset.univ.filter (fun y => p.coeff x ≤ p.coeff y)).card)
  have hn : B.Nonempty := by
    obtain ⟨x, _, hx⟩ := p.coeff.support.exists_min_image p.coeff
      (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le d) h))
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h.le.trans (Finset.card_le_card fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx y hy⟩)⟩⟩
  obtain ⟨x, hx, hx'⟩ := B.exists_max_image p.coeff hn
  refine ⟨p.coeff x, (Finset.mem_filter.mp hx).2, ?_⟩
  by_contra! hbig
  obtain ⟨y, hy, hy'⟩ := Finset.exists_min_image _ p.coeff
    (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le d) hbig))
  have hyB : y ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig.le.trans (Finset.card_le_card
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy' z hz⟩)⟩
  exact (not_lt_of_ge (hx' y hyB)) (Finset.mem_filter.mp hy).2

private theorem clip (d : ℕ) (p : Weights G) :
    ∃ a b, p = a + b ∧ width a ≤ d ∧ Diffuse d b ∧ width b ≤ width p := by
  by_cases h : width p ≤ d
  · exact ⟨p, 0, (add_zero _).symm, h, by simp [Diffuse, mass],
      by rw [width_zero]; exact Nat.zero_le _⟩
  obtain ⟨t, hl, hu⟩ := threshold p (lt_of_not_ge h)
  let b : Weights G := ofCoeff (p.coeff.mapRange (min t) (by simp))
  let a : Weights G := ofCoeff (p.coeff - b.coeff)
  have hb (x : G) : b.coeff x = min t (p.coeff x) := rfl
  have hb' : b.coeff ≤ p.coeff := Finsupp.le_def.mpr fun x => min_le_right _ _
  refine ⟨a, b, ?_, ?_, ?_, Finset.card_le_card (Finsupp.support_mono hb')⟩
  · apply coeff_injective
    rw [coeff_add]
    exact (tsub_add_cancel_of_le hb').symm
  · refine (Finset.card_le_card ?_).trans hu
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra! he
    apply Finsupp.mem_support_iff.mp hx
    change (p.coeff - b.coeff) x = 0
    rw [Finsupp.tsub_apply, hb, min_eq_right he, tsub_self]
  · intro x
    let A := Finset.univ.filter (fun y => t ≤ p.coeff y)
    calc
      (d : ℝ≥0) * b.coeff x ≤ (A.card : ℝ≥0) * t :=
        mul_le_mul (Nat.cast_le.mpr hl) (min_le_left _ _) (zero_le) (zero_le)
      _ = ∑ _y ∈ A, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ y ∈ A, b.coeff y := Finset.sum_congr rfl fun y hy =>
        (min_eq_left (Finset.mem_filter.mp hy).2).symm
      _ ≤ mass b := Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le

variable [AddCommMonoid G]

private theorem pairs_mul {a : Weights G} (ha : Pairs d a) (c : Weights G) :
    Pairs d (a * c) := by
  induction ha with
  | zero => rw [zero_mul]; exact .zero
  | pair r h₁ h₂ => rw [mul_assoc _ r c]; exact .pair _ h₁ h₂
  | add _ _ i j => rw [add_mul]; exact .add i j

private theorem pairs_sum {ι : Type} {I : Finset ι} (f : ι → Weights G)
    (h : ∀ i ∈ I, Pairs d (f i)) : Pairs d (∑ i ∈ I, f i) :=
  Finset.sum_induction f (Pairs d) (fun _ _ => Pairs.add) .zero h

/-- Contributions with at least two diffuse factors and contributions
with just one distinguished factor, grouped by that factor. -/
private def Tagged (d : ℕ) (T : Finset (Weights G)) (p : Weights G) : Prop :=
  ∃ (b : Weights G) (c : Weights G → Weights G),
    Pairs d b ∧ p = b + ∑ t ∈ T, t * c t

variable {T U : Finset (Weights G)} {p q : Weights G}

private theorem tag_pairs (hp : Pairs d p) : Tagged d T p :=
  ⟨p, fun _ => 0, hp, by simp⟩

private theorem tag_mem (hp : p ∈ T) : Tagged d T p := by
  classical
  refine ⟨0, fun t => if t = p then 1 else 0, .zero, ?_⟩
  simp [mul_ite, hp]

private theorem tag_mono (h : T ⊆ U) (hp : Tagged d T p) : Tagged d U p := by
  classical
  obtain ⟨b, c, hb, rfl⟩ := hp
  refine ⟨b, fun t => if t ∈ T then c t else 0, hb, ?_⟩
  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]

private theorem tag_add (hp : Tagged d T p) (hq : Tagged d T q) :
    Tagged d T (p + q) := by
  obtain ⟨a, c, ha, rfl⟩ := hp
  obtain ⟨b, e, hb, rfl⟩ := hq
  refine ⟨a + b, fun t => c t + e t, .add ha hb, ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

private theorem tag_mul (hp : Tagged d T p) (r : Weights G) :
    Tagged d T (p * r) := by
  obtain ⟨a, c, ha, rfl⟩ := hp
  exact ⟨a * r, fun t => c t * r, pairs_mul ha r,
    by simp only [add_mul, Finset.sum_mul, mul_assoc]⟩

private theorem tag_both (ht : ∀ t ∈ T, Diffuse d t)
    (hp : Tagged d T p) (hq : Tagged d T q) : Pairs d (p * q) := by
  obtain ⟨a, c, ha, rfl⟩ := hp
  obtain ⟨b, e, hb, rfl⟩ := hq
  rw [add_mul]
  refine .add (pairs_mul ha _) ?_
  rw [mul_add]
  refine .add ?_ ?_
  · rw [mul_comm]; exact pairs_mul hb _
  · rw [Finset.sum_mul]
    apply pairs_sum
    intro t ht'
    rw [Finset.mul_sum]
    apply pairs_sum
    intro u hu
    rw [mul_mul_mul_comm]
    exact .pair _ (ht _ ht') (ht _ hu)

/-- The untagged part can initiate a new tag at the next operation. -/
private def Ready (d : ℕ) (T : Finset (Weights G)) (p : Weights G) : Prop :=
  ∃ a b, p = a + b ∧ width a ≤ d ∧ Tagged d T b

private theorem ready_mono (h : T ⊆ U) (hp : Ready d T p) : Ready d U p := by
  obtain ⟨a, b, he, ha, hb⟩ := hp
  exact ⟨a, b, he, ha, tag_mono h hb⟩

private theorem next_raw (hd : 2 ≤ d) (ht : ∀ t ∈ T, Diffuse d t)
    (hp : Ready d T p) (hq : Ready d T q) {r : Weights G}
    (op : r = p + q ∨ r = p * q) :
    ∃ a b, r = a + b ∧ width a ≤ d ^ 2 ∧ Tagged d T b := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hp
  obtain ⟨c, e, rfl, hc, he⟩ := hq
  rcases op with rfl | rfl
  · refine ⟨a + c, b + e, add_add_add_comm _ _ _ _, ?_, tag_add hb he⟩
    refine (width_add a c).trans ((Nat.add_le_add ha hc).trans ?_)
    rw [← two_mul, sq]
    exact Nat.mul_le_mul_right _ hd
  · refine ⟨a * c, b * c + e * a + b * e, by ring, ?_,
      tag_add (tag_add (tag_mul hb c) (tag_mul he a)) (tag_pairs (tag_both ht hb he))⟩
    rw [sq]
    exact (width_mul a c).trans (Nat.mul_le_mul ha hc)

/-- The set T is shared by every wire built so far. -/
private theorem run_tags (hd : 2 ≤ d) {s : ℕ} {V : Set (Weights G)} (h : Run s V) :
    ∃ T : Finset (Weights G), T.card ≤ s ∧
      (∀ t ∈ T, Diffuse d t ∧ width t ≤ d ^ 2) ∧ ∀ p ∈ V, Ready d T p := by
  classical
  induction h with
  | start =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro p hp
    exact ⟨p, 0, (add_zero p).symm,
      (show width p ≤ 1 from hp).trans (by omega), tag_pairs .zero⟩
  | @gate s V p q r _ hp hq op ih =>
    obtain ⟨T, hn, ht, hs⟩ := ih
    obtain ⟨a, b, hr, ha, hb⟩ := next_raw hd (fun t h => (ht t h).1)
      (hs p hp) (hs q hq) op
    obtain ⟨a', t, ha', hu, htd, htw⟩ := clip d a
    have hsub : T ⊆ insert t T := Finset.subset_insert _ _
    refine ⟨insert t T, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hn), ?_, ?_⟩
    · intro u h
      rcases Finset.mem_insert.mp h with rfl | hu'
      · exact ⟨htd, htw.trans ha⟩
      · exact ht u hu'
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact ⟨a', t + b, by rw [hr, ha', add_assoc], hu,
          tag_add (tag_mem (Finset.mem_insert_self _ _)) (tag_mono hsub hb)⟩
      · exact ready_mono hsub (hs x hx')

omit [Fintype G] [AddCommMonoid G] in
private theorem width_sum {ι : Type} (T : Finset ι) (f : ι → Weights G)
    {k : ℕ} (h : ∀ i ∈ T, width (f i) ≤ k) :
    width (∑ i ∈ T, f i) ≤ T.card * k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [width_zero]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm _ k]
    exact (width_add _ _).trans (Nat.add_le_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Clip the accumulated contexts once, at the output. -/
public theorem normalForm : Claim.normalForm := by
  intro G _ _ d s V hd h f hf
  obtain ⟨T, hn, ht, hs⟩ := run_tags hd h
  obtain ⟨a, z, rfl, ha, b, c, hb, rfl⟩ := hs f hf
  choose u v he hu hv _ using fun t => clip d (c t)
  refine ⟨a + ∑ t ∈ T, t * u t, b + ∑ t ∈ T, t * v t, ?_, ?_, .add hb ?_⟩
  · have hc : (∑ t ∈ T, t * c t) =
        (∑ t ∈ T, t * u t) + ∑ t ∈ T, t * v t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [he t, mul_add]
    rw [hc, add_left_comm b, add_assoc a]
  · refine (width_add _ _).trans (Nat.add_le_add ha
      ((width_sum T _ ?_).trans (Nat.mul_le_mul_right _ hn)))
    intro t ht'
    rw [show d ^ 3 = d ^ 2 * d by ring]
    exact (width_mul _ _).trans (Nat.mul_le_mul (ht _ ht').2 (hu t))
  · apply pairs_sum
    intro t ht'
    simpa only [mul_one] using Pairs.pair 1 (ht _ ht').1 (hv t)

private theorem mass_add (a b : Weights G) : mass (a + b) = mass a + mass b := by
  simp only [mass, coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem pairs_test {S : Finset G} {δ : ℝ≥0} (h : Test d S δ) (hp : Pairs d p) :
    (∑ x ∈ S, p.coeff x) ≤ δ * mass p := by
  induction hp with
  | zero => simp [mass]
  | pair r h₁ h₂ => exact h _ _ _ h₁ h₂
  | add _ _ i j =>
    rw [mass_add, mul_add]
    simp only [coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]
    exact add_le_add i j

private theorem cover_add (S : Finset G) (a b : Weights G) :
    covered S (a + b) ≤ (width a : ℝ≥0) + ∑ x ∈ S, b.coeff x := by
  classical
  let w : G → ℝ≥0 := fun x => if x ∈ a.coeff.support then 1 else 0
  have hi : (∑ x ∈ S, w x) ≤ (width a : ℝ≥0) := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le).trans ?_
    unfold w width
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    covered S (a + b) ≤ ∑ x ∈ S, (w x + b.coeff x) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ a.coeff.support
      · exact (min_le_left _ _).trans (by unfold w; rw [ite_eq_left hx]; exact le_self_add)
      · have he := Finsupp.notMem_support_iff.mp hx
        exact (min_le_right _ _).trans (by simp [w, he])
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hi le_rfl

public theorem coverage : Claim.coverage := by
  intro G _ _ d s V S δ hd h he f hf
  obtain ⟨a, b, rfl, ha, hb⟩ := normalForm G d s V hd h f hf
  refine (cover_add S a b).trans (add_le_add (Nat.cast_le.mpr ha) ?_)
  rw [mass_add]
  exact (pairs_test he hb).trans (mul_le_mul_of_nonneg_left le_add_self zero_le)

public theorem contained : Claim.contained := by
  intro G _ _ d s V S δ hd h he hδ f hf hsub
  obtain ⟨a, b, rfl, ha, hb⟩ := normalForm G d s V hd h f hf
  have hbs : b.coeff.support ⊆ S := by
    apply Finset.Subset.trans _ hsub
    rw [coeff_add]
    exact Finsupp.support_mono le_add_self
  have hmass : (∑ x ∈ S, b.coeff x) = mass b :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
      Finsupp.notMem_support_iff.mp fun h' => hx (hbs h')
  have hzero : mass b = 0 := by
    by_contra hne
    have hl := mul_lt_mul_of_pos_right hδ (lt_of_le_of_ne zero_le (Ne.symm hne))
    rw [one_mul] at hl
    exact (not_le_of_gt hl) (hmass.symm.trans_le (pairs_test he hb))
  have hb' : b = 0 := by
    apply coeff_injective
    apply Finsupp.ext
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp hzero x
      (Finset.mem_univ _)
  rwa [hb', add_zero]

private theorem diffuse_convolve {H : Type} [Fintype H] [AddCommGroup H]
    {a : Weights H} (ha : Diffuse d a) (b : Weights H) : Diffuse d (a * b) := by
  have h (x : H) :
      (a * b).coeff x = ∑ y, a.coeff (x + -y) * b.coeff y := by
    rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  intro x
  rw [h, Finset.mul_sum]
  unfold mass
  simp_rw [h]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun z y => a.coeff (z + -y) * b.coeff y)]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc, ← Finset.sum_mul]
  have hperm : (∑ z, a.coeff (z + -y)) = mass a :=
    Equiv.sum_comp (Equiv.addRight (-y)) a.coeff
  rw [hperm]
  exact mul_le_mul_of_nonneg_right (ha _) zero_le

public theorem twoSources : Claim.twoSources := by
  intro G _ _ d S δ
  constructor
  · intro ht p q hp hq
    simpa only [mul_one] using ht p q 1 hp hq
  · intro ht p q r hp hq
    rw [mul_assoc]
    exact ht p _ hp (diffuse_convolve hq r)

end TruthMines.Results.ConvolutionCircuits
