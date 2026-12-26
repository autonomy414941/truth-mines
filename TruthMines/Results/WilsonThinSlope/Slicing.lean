module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.WireOrigin
public import TruthMines.Results.WilsonThinSlope.Radius


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

abbrev L3 := Fin 3 → ℤ
abbrev Y := Fin 3 → ℝ

def slab (n : ℕ) : Finset L3 :=
  Finset.Icc (fun _ => -((n / 2 : ℕ) : ℤ)) (fun _ => (((n - 1) / 2 : ℕ) : ℤ))

def combine (i : Axis) (j : L3) (a : ℤ) : Lattice :=
  i.insertNth (α := fun _ => ℤ) a j

@[simp] lemma combine_self (i : Axis) (j : L3) (a : ℤ) : combine i j a i = a :=
  Fin.insertNth_apply_same _ _ _

@[simp] lemma combine_other (i : Axis) (j : L3) (a : ℤ) (t : Fin 3) :
    combine i j a (i.succAbove t) = j t :=
  Fin.insertNth_apply_succAbove _ _ _ _

lemma combine_zero (i : Axis) (j : L3) (a : ℤ) :
    combine i j a = 0 ↔ a = 0 ∧ j = 0 := by
  rw [combine, Fin.insertNth_eq_iff]
  rfl

lemma mem_slab {n : ℕ} {j : L3} :
    j ∈ slab n ↔ ∀ t, j t ∈ band n := by
  simp only [slab, band, Finset.mem_Icc, Pi.le_def, forall_and]

lemma mem_aliases {n : ℕ} {h : Lattice} :
    h ∈ aliases n ↔ ∀ t, h t ∈ band n := by
  simp only [aliases, band, Finset.mem_Icc, Pi.le_def, forall_and]

lemma combine_mem {n : ℕ} (i : Axis) {j : L3} {a : ℤ} :
    combine i j a ∈ aliases n ↔ a ∈ band n ∧ j ∈ slab n := by
  rw [mem_aliases, Fin.forall_iff_succAbove i]
  simp only [combine_self, combine_other, mem_slab]

lemma zero_alias (n : ℕ) : 0 ∈ aliases n :=
  mem_aliases.mpr fun _ => band_zero _

lemma slice_sum {E : Type*} [AddCommMonoid E] (i : Axis) (n : ℕ) (f : Lattice → E) :
    ∑ h ∈ aliases n, f h = ∑ j ∈ slab n, ∑ a ∈ band n, f (combine i j a) := by
  rw [Finset.sum_comm (s := slab n)]
  have hh : ∑ x ∈ band n ×ˢ slab n, f (combine i x.2 x.1) =
      ∑ h ∈ aliases n, f h := by
    apply Finset.sum_equiv (Fin.insertNthEquiv (fun _ => ℤ) i)
    · intro x
      exact (Finset.mem_product (p := x)).trans (combine_mem i).symm
    · intros
      rfl
  rw [Finset.sum_product] at hh
  exact hh.symm

lemma alias_coord (n : ℕ) (k : X) (h : Lattice) (i : Axis) :
    fine n k h i = sample n (k i) (h i) := rfl

lemma wire_in_slice (i : Axis) (n : ℕ) (k : X) (j : L3) (a : ℤ) :
    wire n (‖k‖/n) (fine n k (combine i j a)) i = series i n ‖k‖ (k i) a := by
  rw [wire_dft, alias_coord, combine_self]
  rfl

lemma coord_abs (k : X) (i : Axis) : |k i| ≤ ‖k‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k i

lemma cast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n:ℝ) := by
  exact_mod_cast (by omega : 0 < n)

lemma norm_range {k : X} (hk : k ∈ zone) : ‖k‖ ∈ Icc 0 (2*π) :=
  ⟨norm_nonneg k,norm_zone hk⟩

lemma sample_shift (n : ℕ) (x : ℝ) (a : ℤ) :
    sample n x a - sample n 0 a = x/n := by
  unfold sample
  ring

lemma sample_band {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : a ∈ band n) :
    |sample n 0 a| ≤ π := by
  rw [sample, zero_add, abs_div, abs_mul, abs_of_pos (cast_pos hn),
    abs_of_pos (by positivity : 0 < 2*π), div_le_iff₀ (cast_pos hn)]
  nlinarith [mul_le_mul_of_nonneg_left (band_abs ha) Real.pi_pos.le]

lemma sample_high {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : a ≠ 0)
    {x : ℝ} (hx : |x| ≤ π) : π/n ≤ |sample n x a| := by
  have h : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  rw [sample, abs_div, abs_of_pos (cast_pos hn)]
  gcongr
  have hm : |2*π*a| ≤ |x + 2*π*a| + |x| := by
    simpa using abs_sub (x + 2*π*a) x
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)] at hm
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

lemma fine_mem {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {h : Lattice} (hh : h ∈ aliases n) : extended (fine n k h) := by
  intro i
  have h₁ := sample_band hn (mem_aliases.mp hh i)
  have h₂ := abs_sub_abs_le_abs_sub (sample n (k i) (h i)) (sample n 0 (h i))
  rw [sample_shift, abs_div, abs_of_pos (cast_pos hn)] at h₂
  have h₃ : |k i|/n ≤ π/2 := by
    gcongr
    · exact hk i
    · exact (show (2:ℝ) ≤ n by exact_mod_cast hn)
  rw [alias_coord]
  linarith

lemma fine_large {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone)
    {h : Lattice} (hh : h ≠ 0) : π/n ≤ ‖fine n k h‖ := by
  obtain ⟨i,hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra! h'
    exact hh (funext h')
  exact (sample_high hn hi (hk i)).trans (coord_abs (fine n k h) i)
end

end TruthMines.Results.WilsonThinSlope
