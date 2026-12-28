module

public import TruthMines.Results.SquarefulTriples.JointMass

/-!
# Exact coprimality sieve on the pair region
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def region (e : Bool) (d : ℕ) (t : ℝ) := pairs (side e d) (side false d) t

def primitivePairs (e : Bool) (t : ℝ) :=
  (region e 1 t).filter fun z => z.1.Coprime z.2

variable {e : Bool} {z : ℕ × ℕ} {d : ℕ} {t : ℝ}

lemma mem_region : z ∈ region e d t ↔
    0 < z.1 ∧ 0 < z.2 ∧ side e d z.1 ∧ side false d z.2 ∧ (z.1:ℝ)+z.2 ≤ t :=
  mem_pairs

lemma mem_primitivePairs : z ∈ primitivePairs e t ↔
    (0 < z.1 ∧ 0 < z.2 ∧ side e 1 z.1 ∧ side false 1 z.2 ∧ (z.1:ℝ)+z.2 ≤ t) ∧
      z.1.Coprime z.2 := by rw [primitivePairs,mem_filter,mem_region]

lemma region_filter (e : Bool) (t : ℝ) (d : ℕ) :
    (region e 1 t).filter (fun z => d ∣ z.1.gcd z.2) = region e d t := by
  ext z
  rw [mem_filter,mem_region,mem_region,Nat.dvd_gcd_iff,side_divisor (d:=d) e,
    side_divisor (d:=d) false]
  tauto

lemma region_limits (hz : z ∈ region e d t) :
    0 < z.1.gcd z.2 ∧ (z.1.gcd z.2:ℝ) ≤ t ∧ 0 < d ∧ (d:ℝ) ≤ t ∧ ¬2 ∣ d := by
  obtain ⟨hx,hy,hx',hy',hl⟩ := mem_region.mp hz
  obtain ⟨hd,_⟩ := (side_divisor _).mp hx'
  obtain ⟨⟨he,_⟩,ho⟩ := odd_iff.mp hy'
  have hu : (z.1:ℝ) ≤ t := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hl
  exact ⟨Nat.gcd_pos_of_pos_left _ hx,(Nat.cast_le.mpr (Nat.gcd_le_left _ hx)).trans hu,
    Nat.pos_of_dvd_of_pos hd hx,(Nat.cast_le.mpr (Nat.le_of_dvd hx hd)).trans hu,
    fun h => ho (h.trans he)⟩

lemma region_empty (h : d ∉ segment t ∨ 2 ∣ d) (e : Bool) : region e d t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨_,_,hd,hl,ho⟩ := region_limits hz
  exact h.elim (fun h => h (mem_segment.mpr ⟨hd,hl⟩)) ho

def regionTerm (e : Bool) (t : ℝ) (d : ℕ) : ℝ := oddMu d * #(region e d t)

lemma regionTerm_zero (e : Bool) (t : ℝ) {d : ℕ} (h : d ∉ segment t) : regionTerm e t d = 0 := by
  simp [regionTerm,region_empty (Or.inl h)]

lemma regionTerm_summable (e : Bool) (t : ℝ) : Summable (regionTerm e t) :=
  summable_of_ne_finset_zero (s := segment t) (fun _ h => regionTerm_zero e t h)

lemma pair_sieve (e : Bool) (t : ℝ) : (#(primitivePairs e t):ℝ) = ∑' d, regionTerm e t d := by
  rw [tsum_eq_sum (s:=segment t) (fun _ h => regionTerm_zero e t h),primitivePairs,← sum_boole]
  refine (sum_congr rfl fun z hz => (segment_sieve (region_limits hz).1
    (region_limits hz).2.1).symm).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,nsmul_eq_mul,region_filter,regionTerm,oddMu]
  split
  next h => simp [region_empty (t:=t) (Or.inr h)]
  next => rw [mul_comm]

end SquarefulTriples.Hyperbola
