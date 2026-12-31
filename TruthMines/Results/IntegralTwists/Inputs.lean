module

public import TruthMines.Results.IntegralTwists.PairSum

/-!
# Integral inputs at one fixed extraction factor

The input set is finite by construction, using all the integral roots
for each possible twist. The root-height characterization has no
extraneous cutoff on the variable x.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

/-- Representatives x for twists of root height at most X, with extraction y. -/
def inputs (F : ℤ[X]) (k : ℕ) (X : ℝ) (y : ℕ) : Finset ℤ :=
  (((box (X^F.natDegree)).filter (fun d => Free k d.natAbs)).biUnion fun d =>
    (F - C (d * (y : ℤ)^k)).roots.toFinset).filter (Side F k)

def label (F : ℤ[X]) (k y : ℕ) (x : ℤ) := tag k (F.eval x / (y : ℤ)^k)

variable {F : ℤ[X]} {X : ℝ} {k y v : ℕ} {x z d : ℤ}

lemma ht_le (hn : 0 < F.natDegree) (hX : 0 ≤ X) :
    ht F d ≤ X ↔ |(d : ℝ)| ≤ X^F.natDegree := by
  rw [← pow_le_pow_iff_left₀ (ht_nonneg F d) hX hn.ne', ht_pow hn]

lemma mem_inputs (hn : 0 < F.natDegree) (hX : 0 ≤ X) :
    x ∈ inputs F k X y ↔ Side F k x ∧ ∃ d : ℤ,
      Free k d.natAbs ∧ ht F d ≤ X ∧ F.eval x = d * (y : ℤ)^k := by
  have hp (d : ℤ) : F - C (d * (y : ℤ)^k) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [natDegree_sub_C]; exact hn)
  simp only [inputs,mem_filter,mem_biUnion,mem_box,Multiset.mem_toFinset,mem_roots (hp _),
    IsRoot.def,eval_sub,eval_C,sub_eq_zero,ht_le hn hX]
  tauto

lemma input_criterion (hn : 0 < F.natDegree) (hX : 0 ≤ X) (hy : 0 < y) :
    x ∈ inputs F k X y ↔ Side F k x ∧ Exact k y (F.eval x).natAbs ∧
      ht F (F.eval x) ≤ X*(y : ℝ)^(exponent F k) := by
  rw [mem_inputs hn hX,exact_signed hy]
  have hp : 0 < (y : ℝ)^(exponent F k) := by positivity
  constructor
  · rintro ⟨hs,d,hd,hu,he⟩
    refine ⟨hs,⟨d,hd,he⟩,?_⟩
    rw [he,ht_mul]
    exact mul_le_mul_of_nonneg_right hu hp.le
  · rintro ⟨hs,⟨d,hd,he⟩,hu⟩
    rw [he,ht_mul] at hu
    exact ⟨hs,d,hd,le_of_mul_le_mul_right hu hp,he⟩

lemma label_eq (hy : 0 < y) (h : F.eval x = d * (y : ℤ)^k) :
    label F k y x = tag k d := by
  rw [label,h,Int.mul_ediv_cancel _ (by positivity)]

lemma label_collision (hn : 0 < F.natDegree) (hk : k ≠ 0) (hX : 0 ≤ X)
    (hy : 0 < y) (hv : 0 < v) (hx : x ∈ inputs F k X y) (hz : z ∈ inputs F k X v)
    (he : label F k y x = label F k v z) (hne : (y,x) ≠ (v,z)) :
    Collision F k y v (fun H => 1 ≤ H ∧ H ≤ X) (x,z) := by
  obtain ⟨hs,d,hd,hu,h₁⟩ := (mem_inputs hn hX).mp hx
  obtain ⟨hs',e,_,_,h₂⟩ := (mem_inputs hn hX).mp hz
  rw [label_eq hy h₁,label_eq hv h₂] at he
  have hd' := Int.natAbs_ne_zero.mp (free_ne_zero hd)
  refine ⟨hs,hs',?_,d,e,h₁,h₂,he,ht_one F hd',hu⟩
  change x ≠ z
  intro h
  subst z
  have hab : |d| = |e| := by rw [← abs_tag k d,he,abs_tag]
  have hh := congrArg abs (h₁.symm.trans h₂)
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (Int.natCast_nonneg y),
    abs_of_nonneg (Int.natCast_nonneg v),← hab] at hh
  have hvy := (pow_left_inj₀ (Int.natCast_nonneg y) (Int.natCast_nonneg v) hk).mp
    (mul_left_cancel₀ (abs_ne_zero.mpr hd') hh)
  exact hne (by rw [show y = v by exact_mod_cast hvy])

/-- Twist labels obtained from any finite selection of extraction factors. -/
def collected (F : ℤ[X]) (k : ℕ) (X : ℝ) (Y : Finset ℕ) :=
  Y.biUnion fun y => (inputs F k X y).image (label F k y)

lemma mem_collected {Y : Finset ℕ} :
    d ∈ collected F k X Y ↔ ∃ y ∈ Y, ∃ x ∈ inputs F k X y, label F k y x = d := by
  simp only [collected,mem_biUnion,mem_image]

end IntegralTwists
