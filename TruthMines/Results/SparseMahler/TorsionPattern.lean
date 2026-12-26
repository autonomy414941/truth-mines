module

public import TruthMines.Results.SparseMahler.Mann
public import TruthMines.Results.SparseMahler.Multiplicity

/-!
# Which tests determine the cyclotomic multiplicity?

For a root of unity z and a support S of size k, mark the positive
differences d from S for which z^(k! d) = 1. If no difference is marked,
z is not a root. Otherwise let b be the gcd of the marked differences.
The marks and the order of z^b determine the exact multiplicity, and
that order divides k factorial.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical

def gaps (S : Finset ℕ) := ((S ×ˢ S).image (fun ij ↦ ij.1 - ij.2)).erase 0

def marks (D : Finset ℕ) (k : ℕ) (z : ℂ) := D.filter (fun d ↦ z ^ (period k * d) = 1)

def stepSize (E : Finset ℕ) := E.gcd id

variable {z w : ℂ} {i j k : ℕ} {S D E : Finset ℕ}

lemma gaps_pos {d : ℕ} (h : d ∈ gaps S) : 0 < d :=
  Nat.pos_of_ne_zero (mem_erase.mp h).1

lemma gaps_card (S : Finset ℕ) : #(gaps S) ≤ #S ^ 2 := by
  rw [sq, ← card_product]
  exact card_erase_le.trans card_image_le

lemma stepSize_pos (he : E.Nonempty) (hs : E ⊆ gaps S) : 0 < stepSize E := by
  obtain ⟨d,hd⟩ := he
  exact Nat.pos_of_ne_zero (gcd_ne_zero_iff.mpr ⟨d,hd,(gaps_pos (hs hd)).ne'⟩)

lemma order_step_dvd (hm : marks D k z = E) : orderOf (z ^ stepSize E) ∣ period k := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_right_comm, ← orderOf_dvd_iff_pow_eq_one]
  refine dvd_gcd fun d hd ↦ orderOf_dvd_of_pow_eq_one ?_
  rw [id, ← pow_mul]
  exact (mem_filter.mp (hm.symm ▸ hd : d ∈ marks D k z)).2

private lemma marked (hz : z ≠ 0) (hi : i ∈ S) (hj : j ∈ S) (hlt : j < i)
    (he : (z ^ i) ^ period k = (z ^ j) ^ period k) :
    i-j ∈ marks (gaps S) k z := by
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_image.mpr
    ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩, ?_⟩
  rw [pow_right_comm z i, pow_right_comm z j] at he
  rw [pow_mul]
  apply mul_right_cancel₀ (pow_ne_zero j (pow_ne_zero _ hz))
  rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, he]

private lemma shift_transfer (hz : z ≠ 0) {b h : ℕ} (hh : 0 < h)
    (hz' : IsPrimitiveRoot (z ^ b) h) (hw' : IsPrimitiveRoot (w ^ b) h)
    {t : Finset ℕ} {a : ℕ → ℤ} (hj : ∀ i ∈ t, j ≤ i ∧ b ∣ i-j)
    (he : ∑ i ∈ t, (a i : ℂ) * z ^ i = 0) :
    ∑ i ∈ t, (a i : ℂ) * w ^ i = 0 := by
  have heq (x : ℂ) : ∑ i ∈ t, (a i : ℂ) * x ^ i =
      (∑ i ∈ t, (a i : ℂ) * (x ^ b) ^ ((i-j)/b)) * x ^ j := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hl,hd⟩ := hj i hi
    rw [mul_assoc, ← pow_mul, Nat.mul_div_cancel' hd, ← pow_add, Nat.sub_add_cancel hl]
  rw [heq z] at he
  rw [heq w, sum_transfer hh hz' hw' ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hz)),
    zero_mul]

private lemma marks_transfer (hk : #S ≤ k) (hz : IsOfFinOrder z)
    (hm : marks (gaps S) k z = E) (ho : orderOf (z ^ stepSize E) = orderOf (w ^ stepSize E))
    (t : Finset ℕ) (ht : t ⊆ S) (a : ℕ → ℤ)
    (he : ∑ i ∈ t, (a i : ℂ) * z ^ i = 0) :
    ∑ i ∈ t, (a i : ℂ) * w ^ i = 0 := by
  let f (i : ℕ) := (z ^ i) ^ period k
  have hp := IsPrimitiveRoot.orderOf z
  have hn := hp.ne_zero hz.orderOf_pos.ne'
  rw [← sum_fiberwise_of_maps_to (g := f) (t := t.image f) (fun i hi ↦ mem_image_of_mem f hi)]
  refine sum_eq_zero fun y hy ↦ ?_
  have hrel : ∑ i ∈ t with f i = y, (a i : ℂ) * z ^ i = 0 :=
    mann (e := id) ((card_le_card ht).trans hk) hz.orderOf_pos hp he y
  let u := t.filter (fun i ↦ f i = y)
  obtain ⟨l,hl,hly⟩ := mem_image.mp hy
  have hu : u.Nonempty := ⟨l,mem_filter.mpr ⟨hl,hly⟩⟩
  have hh : 0 < orderOf (z ^ stepSize E) :=
    Nat.pos_of_dvd_of_pos (order_step_dvd hm) (period_pos k)
  apply shift_transfer (j := u.min' hu) hn hh (IsPrimitiveRoot.orderOf _)
    (ho.symm ▸ IsPrimitiveRoot.orderOf (w ^ stepSize E)) _ hrel
  intro i hi
  have hle := u.min'_le i hi
  refine ⟨hle, ?_⟩
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq, Nat.sub_self]; exact dvd_zero _
  obtain ⟨hj,hjy⟩ := mem_filter.mp (u.min'_mem hu)
  obtain ⟨hi,hiy⟩ := mem_filter.mp hi
  have hmem := marked hn (ht hi) (ht hj) hlt (hiy.trans hjy.symm)
  exact gcd_dvd (f := id) (hm ▸ hmem)


variable {P : ℤ[X]}

private lemma empty_marks (hp : P ≠ 0) (hk : #P.support ≤ k) (hz : IsOfFinOrder z)
    (hm : marks (gaps P.support) k z = ∅) : rootMultiplicity z (overC P) = 0 := by
  apply rootMultiplicity_eq_zero
  rw [IsRoot, eval_overC]
  intro h
  have hpz := IsPrimitiveRoot.orderOf z
  have hn := hpz.ne_zero hz.orderOf_pos.ne'
  let j := P.support.min' (support_nonempty.mpr hp)
  have hj : j ∈ P.support := min'_mem _ _
  have h0 := mann (e := id) (a := P.coeff) hk hz.orderOf_pos hpz h ((z ^ j) ^ period k)
  have hjm : j ∈ P.support.filter (fun i ↦ (z ^ id i) ^ period k = (z ^ j) ^ period k) :=
    mem_filter.mpr ⟨hj, rfl⟩
  rw [sum_eq_single_of_mem j hjm] at h0
  · exact mul_ne_zero (Int.cast_ne_zero.mpr (mem_support_iff.mp hj)) (pow_ne_zero _ hn) h0
  · intro i hi hne
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hlt : j < i := lt_of_le_of_ne (min'_le _ _ hi) (Ne.symm hne)
    have hmem := marked hn hi hj hlt he
    rw [hm] at hmem
    exact (notMem_empty _ hmem).elim

/-- The nonnegative multiplicity on the torsion subgroup, zero elsewhere. -/
def torsionCount (P : ℤ[X]) (z : ℂ) : ℤ :=
  if IsOfFinOrder z then (rootMultiplicity z (overC P) : ℤ) else 0

def cell (P : ℤ[X]) (k : ℕ) (E : Finset ℕ) (h : ℕ) (z : ℂ) : Prop :=
  IsOfFinOrder z ∧ marks (gaps P.support) k z = E ∧ orderOf (z ^ stepSize E) = h

/-- The common value on a cell of the finite partition. -/
def cellValue (P : ℤ[X]) (k : ℕ) (E : Finset ℕ) (h : ℕ) : ℤ :=
  if he : ∃ z, cell P k E h z then torsionCount P he.choose else 0

theorem cellValue_bound (hp : P ≠ 0) (hk : #P.support ≤ k) (E : Finset ℕ) (h : ℕ) :
    (cellValue P k E h).natAbs ≤ k := by
  unfold cellValue
  split_ifs with he
  · have hz := he.choose_spec.1
    have hn := (IsPrimitiveRoot.orderOf _).ne_zero hz.orderOf_pos.ne'
    have hh := multiplicity_transfer hp (Subset.refl _) hn hn (fun _ _ _ h ↦ h)
    simpa [torsionCount,hz] using hh.1.le.trans hk
  · simp

theorem cellValue_eq (hp : P ≠ 0) (hk : #P.support ≤ k) {h : ℕ} (hc : cell P k E h z) :
    cellValue P k E h = torsionCount P z := by
  have he : ∃ w, cell P k E h w := ⟨z,hc⟩
  obtain ⟨hz,hm,ho⟩ := hc
  obtain ⟨hw,hm',ho'⟩ := he.choose_spec
  rw [cellValue, dite_eq_left he, torsionCount, torsionCount, ite_eq_left hw, ite_eq_left hz]
  have hn := (IsPrimitiveRoot.orderOf _).ne_zero hz.orderOf_pos.ne'
  have hn' := (IsPrimitiveRoot.orderOf _).ne_zero hw.orderOf_pos.ne'
  exact congrArg Nat.cast (le_antisymm
    (multiplicity_transfer hp (Subset.refl _) hn' hn
      (marks_transfer hk hw hm' (ho'.trans ho.symm))).2
    (multiplicity_transfer hp (Subset.refl _) hn hn'
      (marks_transfer hk hz hm (ho.trans ho'.symm))).2)

theorem no_cells (hp : P ≠ 0) (hk : #P.support ≤ k)
    (hm : marks (gaps P.support) k z = ∅) : torsionCount P z = 0 := by
  by_cases hz : IsOfFinOrder z
  · simp [torsionCount, hz, empty_marks hp hk hz hm]
  · simp [torsionCount, hz]

end TruthMines.Results.SparseMahler
