module

public import TruthMines.Results.SquarefulTriples.SieveCost

/-!
# Exact Möbius inversion on parametrized points

The cutoff can be larger than the radius. In particular the same finite
sum applies at X and 2X without extending either expression by a tail.
-/

open Filter Finset Real ArithmeticFunction Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Slope

variable {f : Form} (h : f.Coprime) {X Y : ℝ} {a : Slope f} {d : ℕ}

lemma mult_of_dvd (hg : d ∣ a.gcd) : ∃ b, mult d b = a := by
  obtain ⟨k,he⟩ := hg
  obtain ⟨b,rfl⟩ := split a he
  refine ⟨mult k b,Slope.ext rfl rfl ?_⟩
  simp [mult,dilate,mul_assoc]

lemma divisible_count (hd : 0 < d) :
    {a ∈ all h X | d ∣ a.gcd}.ncard =
    if d.Coprime (2*f.weight) then (all h (X/d)).ncard else 0 := by
  by_cases hc : d.Coprime (2*f.weight)
  · have he : {a ∈ all h X | d ∣ a.gcd} = mult d '' all h (X/d) := by
      ext a
      constructor
      · rintro ⟨ha,hg⟩
        obtain ⟨b,rfl⟩ := mult_of_dvd hg
        exact ⟨b,((mem_mult h hd).mp ha).2,rfl⟩
      · rintro ⟨b,hb,rfl⟩
        exact ⟨(mem_mult h hd).mpr ⟨hc,hb⟩,by rw [gcd_mult]; exact dvd_mul_right _ _⟩
    rw [he,Set.ncard_image_of_injective _ (mult_inj hd),ite_eq_left hc]
  have he : {a ∈ all h X | d ∣ a.gcd} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨ha,hg⟩
    obtain ⟨b,rfl⟩ := mult_of_dvd hg
    exact hc ((mem_mult h hd).mp ha).1
  simp [he,hc]

def mu (m d : ℕ) : ℝ := if d.Coprime m then moebius d else 0

def indices (Y : ℝ) := Icc 1 ⌊Y⌋₊

lemma sieve_point (hX : 0 ≤ X) (hY : X ≤ Y) (ha : a ∈ all h X) :
    (∑ d ∈ indices Y, if d ∣ a.gcd then (moebius d : ℝ) else 0) = if a.gcd = 1 then 1 else 0 := by
  have ht := gcd_pos h ha
  have hg := (gcd_le h hX ha).trans hY
  have he : (indices Y).filter (· ∣ a.gcd) = a.gcd.divisors := by
    ext d
    rw [indices,mem_filter,mem_Icc,Nat.mem_divisors,and_iff_left ht.ne',and_iff_right_of_imp]
    intro hd
    exact ⟨Nat.pos_of_dvd_of_pos hd ht,(Nat.le_of_dvd ht hd).trans (Nat.le_floor hg)⟩
  rw [← sum_filter,he,mobius_indicator]

theorem mobius (hX : 0 ≤ X) (hY : X ≤ Y) :
    2*(#(f.points X) : ℝ) = ∑ d ∈ indices Y, mu (2*f.weight) d * (all h (X/d)).ncard := by
  classical
  have hf := (all_count h hX).1
  have he : (↑(hf.toFinset.filter (fun a => a.gcd = 1)) : Set (Slope f)) = prim h X := by
    ext a
    simp [prim,slice]
  have hp := (count h X).2
  rw [← he,Set.ncard_coe_finset] at hp
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_mul,← hp,← sum_boole]
  refine (sum_congr rfl fun a ha => (sieve_point h hX hY (hf.mem_toFinset.mp ha)).symm).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have he' : (↑(hf.toFinset.filter (fun a => d ∣ a.gcd)) : Set (Slope f)) =
      {a ∈ all h X | d ∣ a.gcd} := by ext a; simp
  have ht := divisible_count h (X := X) (d := d) (mem_Icc.mp hd).1
  rw [← he',Set.ncard_coe_finset] at ht
  rw [← sum_filter,sum_const,nsmul_eq_mul,ht,mu]
  split <;> simp [mul_comm]

end SquarefulTriples.Form.Slope
