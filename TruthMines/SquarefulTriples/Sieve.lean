import TruthMines.SquarefulTriples.Cells

/-!
# Sieving the lattice in one residue class
-/

open Filter Finset Real ArithmeticFunction

noncomputable section

namespace SquarefulTriples

lemma mobius_indicator {n : ℕ} : ∑ d ∈ n.divisors, (moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have he : ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  exact_mod_cast he

namespace Form

variable (f : Form) {r : ℝ} {m : ℕ} (z : ClassPair m)

def primitive (r : ℝ) (z : ClassPair m) :=
  (f.cell r z).filter (fun w => Nat.Coprime w.1 w.2)

def multiples (r : ℝ) (z : ClassPair m) (d : ℕ) :=
  (f.cell r z).filter (fun w => d ∣ w.1 ∧ d ∣ w.2)

lemma multiples_bound (hr : 0 ≤ r) {d : ℕ} (h : (f.multiples r z d).Nonempty) :
    0 < d ∧ (d : ℝ) ≤ r := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨hw,hd,_⟩ := mem_filter.mp hw
  obtain ⟨hq,hx,_⟩ := (f.mem_disc hr).mp (mem_filter.mp hw).1
  exact ⟨Nat.pos_of_dvd_of_pos hd hx, le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hx hd))
    (f.bounds hr hq).1⟩

lemma sieve (hr : 0 ≤ r) :
    (#(f.primitive r z) : ℝ) = ∑' d : ℕ, (moebius d : ℝ) * #(f.multiples r z d) := by
  let t := range (⌊r⌋₊+1)
  rw [tsum_eq_sum (s := t)]
  · have hs (w : ℕ × ℕ) (hw : w ∈ f.cell r z) :
        ∑ d ∈ t, (if d ∣ w.1 ∧ d ∣ w.2 then (moebius d : ℝ) else 0) =
          if Nat.Coprime w.1 w.2 then (1 : ℝ) else 0 := by
      have hx := ((f.mem_disc hr).mp (mem_filter.mp hw).1).2.1
      have h₀ : Nat.gcd w.1 w.2 ≠ 0 := (Nat.gcd_pos_of_pos_left _ hx).ne'
      simp only [← sum_filter,Nat.coprime_iff_gcd_eq_one,← mobius_indicator]
      have he : t.filter (fun d => d ∣ w.1 ∧ d ∣ w.2) = (Nat.gcd w.1 w.2).divisors := by
        ext d
        rw [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,and_iff_left h₀,and_iff_right_of_imp]
        intro hd
        have h := (f.multiples_bound z hr (d := d) ⟨w,mem_filter.mpr ⟨hw,hd⟩⟩).2
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor h))
      rw [he]
    rw [primitive,← sum_boole]
    refine (sum_congr rfl fun w hw => (hs w hw).symm).trans ?_
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  · intro d hd
    have hh : f.multiples r z d = ∅ := by
      by_contra! h
      have := (f.multiples_bound z hr h).2
      exact hd (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor this)))
    simp [hh]

lemma unit_of_multiple (hz : IsCoprime z.1 z.2) {d : ℕ}
    (h : (f.multiples r z d).Nonempty) : Nat.Coprime d m := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨hw,⟨u,hu⟩,⟨v,hv⟩⟩ := mem_filter.mp hw
  have he := (mem_filter.mp hw).2
  obtain ⟨a,b,hab⟩ := hz
  rw [← he] at hab
  simp only [residue,hu,hv,Nat.cast_mul] at hab
  apply (ZMod.isUnit_iff_coprime d m).mp
  exact isUnit_of_dvd_one ⟨a*u+b*v,hab.symm.trans (by ring)⟩

end Form
end SquarefulTriples
