module

public import TruthMines.Results.SquarefulTriples.Dilation

/-!
# Each common divisor contributes a scaled signed count
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {X : ℝ} {d : ℕ}

lemma one_of_point (hX : 0 ≤ X) {p : Coord} (hp : p ∈ f.points X) : 1 ≤ X := by
  obtain ⟨hv,ht⟩ := f.mem_points.mp hp
  have hc : (1 : ℝ) ≤ f.c := by exact_mod_cast f.hc
  have hz : (1 : ℝ) ≤ p.z := by exact_mod_cast (show (1 : ℤ) ≤ p.z by have := hv.2.1; omega)
  have he : 1 ≤ X^4 := (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hz)).trans ht
  by_contra! h
  exact (pow_lt_one₀ hX h (by decide : 4 ≠ 0)).not_ge he

namespace Slope

variable (h : f.Coprime) {a : Slope f}

lemma remove_gcd (ha : a ∈ all h X) (hg : a.gcd = d) :
    d.Coprime (2*f.weight) ∧ ∃ b ∈ prim h (X/d), mult d b = a := by
  have hd : 0 < d := hg ▸ gcd_pos h ha
  obtain ⟨b,rfl⟩ := a.split hg
  rw [mem_mult h hd] at ha
  rw [gcd_mult] at hg
  have hb : b.gcd = 1 := Nat.eq_of_mul_eq_mul_left hd (by rw [mul_one,hg])
  exact ⟨ha.1,b,⟨ha.2,hb⟩,rfl⟩

lemma gcd_le (hX : 0 ≤ X) (ha : a ∈ all h X) : (a.gcd : ℝ) ≤ X := by
  obtain ⟨_,b,hb,_⟩ := remove_gcd h ha rfl
  have hp := ((mem_prim h).mp hb).2
  have hd : 0 < (a.gcd : ℝ) := by exact_mod_cast gcd_pos h ha
  simpa only [one_mul] using (le_div_iff₀ hd).mp (one_of_point (by positivity) hp)

lemma slice_exact (hd : 0 < d) (hc : d.Coprime (2*f.weight)) :
    slice (all h X) gcd d = mult d '' prim h (X/d) := by
  ext a
  constructor
  · exact fun ⟨ha,hg⟩ => (remove_gcd h ha hg).2
  · rintro ⟨b,⟨hb,hg⟩,rfl⟩
    exact ⟨(mem_mult h hd).mpr ⟨hc,hb⟩,by rw [gcd_mult,hg,mul_one]⟩

lemma slice_count (X : ℝ) (hd : 0 < d) :
    (slice (all h X) gcd d).Finite ∧ (slice (all h X) gcd d).ncard =
      if d.Coprime (2*f.weight) then 2 * #(f.points (X/d)) else 0 := by
  by_cases hc : d.Coprime (2*f.weight)
  · rw [ite_eq_left hc,slice_exact h hd hc,Set.ncard_image_of_injective _ (mult_inj hd)]
    exact ⟨(count h _).1.image _,(count h _).2⟩
  have he : slice (all h X) gcd d = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun _ ha => hc (remove_gcd h ha.1 ha.2).1
  simp [hc,he]

lemma all_count (hX : 0 ≤ X) :
    (all h X).Finite ∧ (all h X).ncard =
      ∑ d ∈ Icc 1 ⌊X⌋₊, if d.Coprime (2*f.weight) then 2 * #(f.points (X/d)) else 0 := by
  have hm (a) (ha : a ∈ all h X) : a.gcd ∈ Icc 1 ⌊X⌋₊ :=
    mem_Icc.mpr ⟨gcd_pos h ha,Nat.le_floor (gcd_le h hX ha)⟩
  obtain ⟨hf,he⟩ := sum_slices hm (fun d hd => (slice_count h X (mem_Icc.mp hd).1).1)
  exact ⟨hf,he.trans (sum_congr rfl fun d hd => (slice_count h X (mem_Icc.mp hd).1).2)⟩

end Slope
end SquarefulTriples.Form
