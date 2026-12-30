module
public import TruthMines.Results.BooleanPhaseLattice.Statement
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring

namespace TruthMines.Results.BooleanPhaseLattice

open Finset Submodule

variable {n : ℕ} {A B : Point n} {H : Family n} {k : ℕ} {f g : Table n}

private theorem mem_cube (X : Point n) : X ∈ cube n :=
  mem_powerset.mpr (subset_univ _)

private theorem mono_empty : mono (∅ : Point n) = 1 := by
  funext X
  simp [mono]

private theorem mono_mul (A B : Point n) : mono A * mono B = mono (A ∪ B) := by
  funext X
  by_cases ha : A ⊆ X <;> by_cases hb : B ⊆ X <;>
    simp [mono, union_subset_iff, ha, hb]

private theorem eval_at (c : Table n) (X : Point n) :
    evaluate c X = ∑ A ∈ X.powerset, c A := by
  have he : {A ∈ cube n | A ⊆ X} = X.powerset := by
    ext B
    simp [mem_cube]
  rw [evaluate, sum_apply, ← he, sum_filter]
  exact sum_congr rfl fun A _ => by
    by_cases h : A ⊆ X <;> simp [mono, h]

private theorem eval_inj : Function.Injective (evaluate (n := n)) := by
  intro c d h
  funext X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have ht := congrFun h X
    have hm : X ∈ X.powerset := mem_powerset.mpr (Subset.refl _)
    rw [eval_at, eval_at, ← sum_erase_add _ c hm, ← sum_erase_add _ d hm] at ht
    have he : ∑ A ∈ X.powerset.erase X, c A = ∑ A ∈ X.powerset.erase X, d A := by
      refine sum_congr rfl fun A hA => ih A ?_
      obtain ⟨hne, ha⟩ := mem_erase.mp hA
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ha, hne⟩
    rw [he] at ht
    exact add_left_cancel ht

private theorem eval_add (c d : Table n) : evaluate (c+d) = evaluate c + evaluate d := by
  funext X
  simp only [eval_at, Pi.add_apply, sum_add_distrib]

private theorem eval_smul (z : ℤ) (c : Table n) : evaluate (z • c) = z • evaluate c := by
  funext X
  simp only [eval_at, Pi.smul_apply, smul_eq_mul, mul_sum]

private theorem eval_single (A : Point n) (v : ℤ) :
    evaluate (Pi.single A v) = v • mono A := by
  rw [evaluate, sum_eq_single_of_mem A (mem_cube A)]
  · simp
  · intro B _ h
    simp [h]

/-- Correct a largest remaining input. A full monomial at that point
vanishes on all other inputs of no greater cardinality. -/
private theorem interpolate (f : Table n) (s : Finset (Point n)) :
    ∃ c, ∀ X ∈ s, evaluate c X = f X := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨A, ha, hm⟩ := s.exists_max_image Finset.card hs
      obtain ⟨c, hc⟩ := ih (s.erase A) (erase_ssubset ha)
      refine ⟨c + Pi.single A (f A - evaluate c A), ?_⟩
      intro X hx
      rw [eval_add, eval_single, Pi.add_apply]
      by_cases e : X = A
      · subst X
        simp [mono]
      · have hn : ¬ A ⊆ X := fun h => e (eq_of_subset_of_card_le h (hm X hx)).symm
        rw [hc X (mem_erase.mpr ⟨e, hx⟩)]
        simp [mono, hn]
    · exact ⟨0, fun X hx => (hs ⟨X, hx⟩).elim⟩

public theorem coordinates : Claim.coordinates := by
  intro n
  refine ⟨eval_inj, ?_⟩
  intro f
  obtain ⟨c, hc⟩ := interpolate f (cube n)
  exact ⟨c, funext fun X => hc X (mem_cube X)⟩

/-- The second spanning family has independent directions after identifying
repeated supports. -/
private def generator (H : Family n) : Set (Table n) :=
  {f | ∃ k A, Cover H k A ∧ f = (2 : ℤ)^k • mono A}

private def diagonalSpan (H : Family n) : Submodule ℤ (Table n) :=
  span ℤ (generator H)

private theorem gen_mem (h : Cover H k A) : (2 : ℤ)^k • mono A ∈ diagonalSpan H :=
  subset_span (show _ ∈ generator H from ⟨k, A, h, rfl⟩)

private theorem double_mono (hf : f ∈ diagonalSpan H) (hb : B ∈ H) :
    f * ((2 : ℤ) • mono B) ∈ diagonalSpan H := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, A, h, rfl⟩ := hx
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, mono_mul]
    exact gen_mem (h.step hb)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul z x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ z hx

private theorem phase_mem (h : Phase H f) : f ∈ diagonalSpan H := by
  induction h with
  | one => simpa [mono_empty] using gen_mem (Cover.empty (H := H))
  | flip _ ha ih =>
    rw [mul_sub, mul_one]
    exact sub_mem ih (double_mono ih ha)

private theorem phase_mul (hf : Phase H f) (hg : Phase H g) : Phase H (f * g) := by
  induction hg with
  | one => simpa using hf
  | flip _ ha ih =>
    rw [← mul_assoc]
    exact ih.flip ha

private theorem mul_in_lattice (hf : f ∈ lattice H) (hg : Phase H g) :
    f * g ∈ lattice H := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact subset_span (show Phase H _ from phase_mul hx hg)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact add_mem hx hy
  | smul z x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ z hx

private theorem one_mem_lattice (H : Family n) : (1 : Table n) ∈ lattice H :=
  subset_span (show Phase H _ from .one)

private theorem check_factor (hf : f ∈ lattice H) (hq : Phase H (1 - (2 : ℤ) • g)) :
    f * ((2 : ℤ) • g) ∈ lattice H := by
  have hp := mul_in_lattice hf hq
  rw [mul_sub, mul_one] at hp
  simpa using sub_mem hf hp

private theorem cover_mem (h : Cover H k A) : (2 : ℤ)^k • mono A ∈ lattice H := by
  induction h with
  | empty => simpa [mono_empty] using one_mem_lattice H
  | @step i A B _ hb ih =>
    have hp : Phase H (1 - (2 : ℤ) • mono B) := by
      simpa using (Phase.one (H := H)).flip hb
    have hh := check_factor ih hp
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, mono_mul] at hh
    exact hh

private theorem lattice_eq (H : Family n) : lattice H = diagonalSpan H := by
  refine le_antisymm (span_le.mpr fun _ h => phase_mem h) (span_le.mpr ?_)
  rintro f ⟨i, A, h, rfl⟩
  exact cover_mem h

private def Allowed (H : Family n) (A : Point n) (z : ℤ) : Prop :=
  z = 0 ∨ ∃ k, Cover H k A ∧ (2 : ℤ)^k ∣ z

private theorem allowed_add {x y : ℤ} (hx : Allowed H A x) (hy : Allowed H A y) :
    Allowed H A (x+y) := by
  rcases hx with rfl | ⟨i, hi, hx⟩
  · simpa using hy
  rcases hy with rfl | ⟨j, hj, hy⟩
  · rw [add_zero]; exact Or.inr ⟨i, hi, hx⟩
  right
  rcases le_total i j with hij | hji
  · exact ⟨i, hi, dvd_add hx ((pow_dvd_pow _ hij).trans hy)⟩
  · exact ⟨j, hj, dvd_add ((pow_dvd_pow _ hji).trans hx) hy⟩

private theorem expand (hf : f ∈ diagonalSpan H) :
    ∃ c : Table n, evaluate c = f ∧ ∀ A, Allowed H A (c A) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, A, h, rfl⟩ := hx
    refine ⟨Pi.single A ((2 : ℤ)^i), eval_single _ _, ?_⟩
    intro B
    by_cases e : B = A
    · subst B
      right
      exact ⟨i, h, by simp⟩
    · exact Or.inl (by simp [e])
  | zero =>
    exact ⟨0, by simp [evaluate], fun _ => Or.inl rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl, hc⟩ := hx
    obtain ⟨d, rfl, hd⟩ := hy
    exact ⟨c+d, eval_add _ _, fun A => allowed_add (hc A) (hd A)⟩
  | smul z x _ hx =>
    obtain ⟨c, rfl, hc⟩ := hx
    refine ⟨z • c, eval_smul _ _, ?_⟩
    intro A
    rw [Pi.smul_apply, smul_eq_mul]
    rcases hc A with h | ⟨i, hi, hd⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨i, hi, dvd_mul_of_dvd_right hd z⟩

public theorem diagonal : Claim.diagonal := by
  intro n H c
  constructor
  · intro h
    rw [lattice_eq] at h
    obtain ⟨d, e, hd⟩ := expand h
    exact eval_inj e ▸ hd
  · intro h
    refine Submodule.sum_mem _ fun A _ => ?_
    rcases h A with hc | ⟨i, hi, z, hz⟩
    · simp [hc]
    · rw [hz, mul_comm, ← smul_smul]
      exact Submodule.smul_mem _ z (cover_mem hi)

private theorem mass_add (f g : Table n) : mass (f+g) = mass f + mass g := by
  simp [mass, sum_add_distrib]

private theorem mass_smul (v : ℤ) (f : Table n) : mass (v • f) = v * mass f := by
  simp [mass, mul_sum]

private theorem mass_mono (A : Point n) : mass (mono A) = (2 : ℤ)^(n-A.card) := by
  simp only [mass, mono, cube, sum_boole, ← Icc_eq_filter_powerset,
    card_Icc_finset (subset_univ A), card_univ, Fintype.card_fin, Int.natCast_pow]
  rfl

private theorem missing (H : Family n) (j : ℕ)
    (h : ¬ ∃ k A, Cover H k A ∧ k + (n - A.card) ≤ j)
    (hf : f ∈ diagonalSpan H) : (2 : ℤ)^(j+1) ∣ mass f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, A, ha, rfl⟩ := hx
    rw [mass_smul, mass_mono, ← pow_add]
    exact pow_dvd_pow _ (Nat.lt_of_not_ge fun he => h ⟨i, A, ha, he⟩)
  | zero => simp [mass]
  | add x y _ _ hx hy =>
    rw [mass_add]
    exact dvd_add hx hy
  | smul z x _ hx =>
    rw [mass_smul]
    exact dvd_mul_of_dvd_right hx _

private theorem too_large {a b : ℕ} (h : a < b) : ¬ (2 : ℤ)^b ∣ (2 : ℤ)^a := by
  intro hd
  have hc := (pow_dvd_pow_iff (show (2 : ℤ) ≠ 0 by decide)
    (show ¬ IsUnit (2 : ℤ) by rw [isUnit_iff_dvd_one]; decide)).mp hd
  exact Nat.not_le_of_lt h hc

public theorem totals : Claim.totals := by
  intro n H j
  constructor
  · rintro ⟨f, hf, hn⟩
    by_contra h
    rw [lattice_eq] at hf
    exact hn (missing H j h hf)
  · rintro ⟨k, A, h, he⟩
    refine ⟨_, cover_mem h, ?_⟩
    rw [mass_smul, mass_mono, ← pow_add]
    exact too_large (Nat.lt_succ_of_le he)

private theorem cost_branch (h : Branch H k f) : (2 : ℤ)^k • f ∈ lattice H := by
  induction h with
  | start => simpa using one_mem_lattice H
  | check _ hq ih =>
    have hp := check_factor ih hq
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ] at hp
    exact hp

private theorem cover_size {d : ℕ} (h : Cover (low n d) k A) : A.card ≤ k*d := by
  induction h with
  | empty => simp
  | @step i A B _ hb ih =>
    rw [Nat.succ_mul]
    exact (card_union_le A B).trans (Nat.add_le_add ih hb)

private theorem low_mass {d j : ℕ} (hd : 1 ≤ d) (h : (k+j)*d < n)
    (hb : Branch (low n d) k f) : (2 : ℤ)^(j+1) ∣ mass f := by
  have hno : ¬ ∃ i A, Cover (low n d) i A ∧ i + (n - A.card) ≤ k+j := by
    rintro ⟨i, A, ha, hi⟩
    have hmul := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul] at hmul
    have hs := cover_size ha
    have ht : n - A.card ≤ (n - A.card)*d := Nat.le_mul_of_pos_right _ hd
    omega
  have hmem := cost_branch hb
  rw [lattice_eq] at hmem
  have ht := missing _ _ hno hmem
  rw [mass_smul, Nat.add_assoc, pow_add, mul_dvd_mul_iff_left
    (pow_ne_zero k (show (2 : ℤ) ≠ 0 by decide))] at ht
  exact ht

public theorem cuts : Claim.cuts := by
  intro n d k m j hd f w h hf
  by_contra hn
  exact hf (dvd_sum fun i _ => dvd_mul_of_dvd_right (low_mass hd (Nat.lt_of_not_ge hn) (h i)) _)

private theorem mono_branch {d : ℕ} (h : A.card ≤ k*d) :
    Branch (low n d) k (mono A) := by
  induction k generalizing A with
  | zero =>
    have e : A = ∅ := card_eq_zero.mp (by simpa using h)
    rw [e, mono_empty]
    exact .start
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨B, hb, he⟩ := exists_subset_card_eq (min_le_right d A.card)
    have hi : (A \ B).card ≤ k*d := by
      rw [card_sdiff_of_subset hb, he]
      omega
    have hm : B ∈ low n d := he.le.trans (min_le_left _ _)
    have hp : Phase (low n d) (1 - (2 : ℤ) • mono B) := by
      simpa using (Phase.one (H := low n d)).flip hm
    have hr := (ih hi).check hp
    rw [mono_mul, sdiff_union_of_subset hb] at hr
    exact hr

public theorem sharp : Claim.sharp := by
  intro n d k h
  exact ⟨mono_branch (by simpa using h), by simp [mass_mono]⟩

/-! A missing guard variable makes the contribution of a monomial cancel
in the product over the guard cube. Only affine payload terms can remain. -/

private theorem flip_square (A : Point n) :
    (1 - (2 : ℤ) • mono A) * (1 - (2 : ℤ) • mono A) = 1 := by
  funext X
  by_cases h : A ⊆ X <;> simp [mono, h]

private theorem phase_square (h : Phase H f) : f * f = 1 := by
  induction h with
  | one => simp
  | flip _ _ ih => rw [mul_mul_mul_comm, flip_square, ih, mul_one]

private theorem product_phase {ι : Type} (s : Finset ι) (p : ι → Table n)
    (h : ∀ i ∈ s, Phase H (p i)) : Phase H (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Phase.one (H := H))
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact phase_mul (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

variable {m g' : ℕ}

private theorem guard_factor (A : Point m) (B V : Point g')
    (h : A.card + B.card ≤ V.card + 1) :
    Phase (low m 1) (∏ Y ∈ V.powerset, if B ⊆ Y then 1 - (2 : ℤ) • mono A else 1) := by
  by_cases hv : B ⊆ V
  · rw [prod_ite, prod_const, prod_const, one_pow, mul_one, ← Icc_eq_filter_powerset,
      card_Icc_finset hv]
    by_cases e : V.card ≤ B.card
    · have ha : A ∈ low m 1 := show A.card ≤ 1 by omega
      rw [Nat.sub_eq_zero_of_le e, pow_zero, pow_one]
      simpa using (Phase.one (H := low m 1)).flip ha
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero
        (show V.card - B.card ≠ 0 by omega)
      rw [hi, pow_succ', pow_mul, pow_two, flip_square, one_pow]
      exact .one
  · rw [prod_eq_one (fun Y hy => ite_eq_right (fun e => hv (Subset.trans e (mem_powerset.mp hy))))]
    exact .one

private theorem guard_product {d : ℕ} {p : Point g' → Table m} (h : Joint m g' d p)
    (V : Point g') (hv : d ≤ V.card) : Phase (low m 1) (∏ Y ∈ V.powerset, p Y) := by
  induction h with
  | one => simpa using (Phase.one (H := low m 1))
  | flip _ ha ih =>
    rw [prod_mul_distrib]
    exact phase_mul ih (guard_factor _ _ V (ha.trans (Nat.succ_le_succ hv)))

public theorem active : Claim.active := by
  intro m g d p hp h V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases hv : V.card < d
    · exact h V hv
    have ht := guard_product hp V (Nat.le_of_not_gt hv)
    have hr : Phase (low m 1) (∏ Y ∈ V.powerset.erase V, p Y) := by
      refine product_phase _ _ fun Y hy => ih Y ?_
      obtain ⟨hne, ha⟩ := mem_erase.mp hy
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ha, hne⟩
    rw [← prod_erase_mul _ p (show V ∈ V.powerset by simp)] at ht
    have hs := phase_mul hr ht
    rw [← mul_assoc, phase_square hr, one_mul] at hs
    exact hs

/-- The sign change on each input coordinate is independent of the
assignment to the other coordinates. -/
private def Label (A : Point n) (f : Table n) : Prop :=
  ∀ i (X : Point n), i ∉ X →
    f (insert i X) = if i ∈ A then -f X else f X

private theorem label_mul {A B : Point n} (ha : Label A f) (hb : Label B g) :
    Label (symmDiff A B) (f * g) := by
  intro i X hi
  rw [Pi.mul_apply, Pi.mul_apply, ha _ _ hi, hb _ _ hi]
  by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [mem_symmDiff, h1, h2]

private theorem label_mono (A : Point n) (h : A.card ≤ 1) :
    Label A (1 - (2 : ℤ) • mono A) := by
  intro i X hi
  by_cases ha : i ∈ A
  · have e : A = {i} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by simpa using h) |>.symm
    simp [e, mono, hi]
  · have e : A ⊆ insert i X ↔ A ⊆ X := by
      refine ⟨fun hs j hj => ?_, fun hs => Subset.trans hs (subset_insert _ _)⟩
      rcases mem_insert.mp (hs hj) with rfl | hx
      · exact (ha hj).elim
      exact hx
    simp [mono, e, ha]

private theorem affine_label (h : Phase (low n 1) f) : ∃ A, Label A f := by
  induction h with
  | one => exact ⟨∅, by intro i X _; simp⟩
  | flip _ ha ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨_, label_mul hA (label_mono _ ha)⟩

private def walsh (A : Point n) : Table n := fun X => (-1 : ℤ)^(X ∩ A).card

private theorem label_walsh (A : Point n) : Label A (walsh A) := by
  intro i X hi
  by_cases ha : i ∈ A
  · simp [walsh, ha, insert_inter_of_mem ha, hi, pow_succ]
  · simp [walsh, ha, insert_inter_of_notMem ha]

private theorem balanced (h : Label A f) (hne : A ≠ ∅) : mass f = 0 := by
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
  let s := (univ : Point n).erase i
  have he : i ∉ s := notMem_erase _ _
  have hu : (univ : Point n) = insert i s := (insert_erase (mem_univ i)).symm
  rw [mass, cube, hu, sum_powerset_insert he, ← sum_add_distrib]
  refine sum_eq_zero fun X hx => ?_
  have hh : i ∉ X := fun hix => he (mem_powerset.mp hx hix)
  simp [h i X hh, hi]

private theorem ortho (h : Label A f) (e : B ≠ A) : mass (walsh B * f) = 0 := by
  apply balanced (label_mul (label_walsh _) h)
  intro hem
  apply e
  ext i
  have hn : i ∉ symmDiff B A := by rw [hem]; simp
  rw [mem_symmDiff] at hn
  tauto

private theorem walsh_unit (A X : Point n) : walsh A X = 1 ∨ walsh A X = -1 := by
  unfold walsh
  induction (X ∩ A).card with
  | zero => simp
  | succ k ih => rcases ih with e | e <;> simp [pow_succ, e]

private theorem odd_transform (hf : ¬ (2 : ℤ) ∣ mass f) (A : Point n) :
    mass (walsh A * f) ≠ 0 := by
  intro he
  apply hf
  rw [← sub_zero (mass f), ← he, mass, mass, ← sum_sub_distrib]
  refine dvd_sum fun X _ => ?_
  rw [Pi.mul_apply]
  rcases walsh_unit A X with e | e
  · simp [e]
  · exact ⟨f X, by rw [e]; ring⟩

private theorem supported {K : Type} [Field K] [CharZero K]
    {t : ℕ} {p : Fin t → Table n} {L : Fin t → Point n}
    (hp : ∀ i, Label (L i) (p i)) (w : Fin t → K)
    (hf : ¬ (2 : ℤ) ∣ mass f)
    (he : ∀ X, (f X : K) = ∑ i, w i * (p i X : K)) (A : Point n) :
    A ∈ univ.image L := by
  by_contra hn
  have hz : ∀ i, mass (walsh A * p i) = 0 := fun i =>
    ortho (hp i) (fun e => hn (mem_image.mpr ⟨i, mem_univ i, e.symm⟩))
  apply (Int.cast_ne_zero (α := K)).mpr (odd_transform hf A)
  calc
    (mass (walsh A * f) : K) =
        ∑ X ∈ cube n, ∑ i, w i * ((walsh A X : K) * (p i X : K)) := by
      rw [mass, Int.cast_sum]
      refine sum_congr rfl fun X _ => ?_
      rw [Pi.mul_apply, Int.cast_mul, he, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ i, w i * (mass (walsh A * p i) : K) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [mass, Int.cast_sum, Pi.mul_apply, Int.cast_mul, mul_sum]
    _ = 0 := by simp [hz]

private theorem minus_phase (n : ℕ) : Phase (low n 1) (-1) := by
  have ha : (∅ : Point n) ∈ low n 1 := show (∅ : Point n).card ≤ 1 by simp
  have hp := (Phase.one (H := low n 1)).flip ha
  have e : (1 : Table n) * (1 - (2 : ℤ) • mono (∅ : Point n)) = -1 := by
    funext X
    simp [mono]
  rwa [e] at hp

public theorem protection : Claim.protection := by
  intro m g d j S p h Y hy
  induction h with
  | input a =>
    have ha : ({a} : Point m) ∈ low m 1 := show ({a} : Point m).card ≤ 1 by simp
    exact ⟨by simpa using (Phase.one (H := low m 1)).flip ha, by simp⟩
  | fixed S j b =>
    dsimp only
    by_cases e : b Y = true
    · rw [ite_eq_left e]
      exact ⟨minus_phase _, fun _ => Or.inr rfl⟩
    · rw [ite_eq_right e]
      exact ⟨.one, fun _ => Or.inl rfl⟩
  | xor _ _ ip iq =>
    rw [Pi.mul_apply]
    refine ⟨phase_mul ip.1 iq.1, fun h => ?_⟩
    rcases ip.2 h with ep | ep <;> rcases iq.2 h with eq | eq <;> simp [ep, eq]
  | relax _ hst hkj ih =>
    refine ⟨ih.1, fun hh => ih.2 ?_⟩
    have hle := card_le_card (inter_subset_inter hst (Subset.refl Y))
    omega
  | reset _ ih => exact ⟨ih.1, by simp⟩
  | @guard S j p a _ ha ih =>
    dsimp only
    by_cases e : a ∈ Y
    · rw [ite_eq_left e]
      refine ⟨ih.1, fun hh => ih.2 ?_⟩
      rw [insert_inter_of_mem e, card_insert_of_notMem (by simp [ha])] at hh
      exact Nat.lt_of_succ_lt_succ hh
    · rw [ite_eq_right e]
      exact ⟨.one, fun _ => Or.inl rfl⟩
  | @gate S p q _ _ ip iq =>
    dsimp only
    have hlt : (S ∩ Y).card < d :=
      lt_of_le_of_lt (card_le_card inter_subset_right) hy
    rcases ip.2 hlt with e | e
    · have ex : (fun X => if p Y X = -1 then q Y X else (1 : ℤ)) = (1 : Table m) := by
        funext X
        simp [e]
      rw [ex]
      exact ⟨.one, by simp⟩
    · have ex : (fun X => if p Y X = -1 then q Y X else (1 : ℤ)) = q Y := by
        funext X
        simp [e]
      rw [ex]
      exact ⟨iq.1, by simp⟩

private theorem projected {d : ℕ} {p : Point g' → Table m}
    (hp : Joint m g' d p) (hs : Stage m g' d ∅ 0 p) (U : Point g') :
    Phase (low m 1) (p U) :=
  active m g' d p hp (fun Y hy => (protection m g' d 0 _ p hs Y hy).1) U

public theorem guarded : Claim.guarded := by
  intro K _ _ m g d t U f p w hf hp ha he
  have hl : ∀ i, ∃ A, Label A (p i U) := fun i =>
    affine_label (projected (hp i) (ha i) U)
  choose L hL using hl
  have hc : cube m ⊆ univ.image L :=
    fun X _ => supported (p := fun i => p i U) hL w hf he X
  have hsize := (card_le_card hc).trans card_image_le
  simpa [cube] using hsize

private theorem label_const (h : Label ∅ f) (X : Point n) : f X = f ∅ := by
  induction X using Finset.induction_on with
  | empty => rfl
  | @insert i X hi ih => simpa [ih] using h i X hi

private theorem affine_mass (h : Phase (low n 1) f) : (2 : ℤ)^n ∣ mass f := by
  obtain ⟨A, ha⟩ := affine_label h
  by_cases e : A = ∅
  · subst A
    have hconstant : mass f = ∑ _ ∈ cube n, f ∅ :=
      sum_congr rfl fun X _ => label_const ha X
    exact ⟨f ∅, by rw [hconstant]; simp [cube]⟩
  · simp [balanced ha e]

public theorem guardedTotals : Claim.guardedTotals := by
  intro m g d t p w hp hs
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right
    (dvd_sum fun Y _ => affine_mass (projected (hp i) (hs i) Y)) _

end TruthMines.Results.BooleanPhaseLattice
