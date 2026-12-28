module

public import TruthMines.Results.SphericalPoints.Pack
public import TruthMines.Results.SphericalPoints.Reduction

/-!
# Polynomial coefficient bounds in reduced coordinates
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints.Reduction

variable {s : Signature} (d : Reduction s)

lemma radius_le {C : ℝ} (hc : 0 ≤ C) (h : ∀ i k, |(d.N.F i).coeff k| ≤ C) :
    d.r ≤ 1 + 2*d.N.e.W*s.m*C := by
  have hw := d.N.e.pos
  rcases le_total d.r 1 with hp|hp
  · exact hp.trans (le_add_of_nonneg_right (by positivity))
  have hr := d.pos
  have hz : |d.r⁻¹*d.r⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hp)).trans
      (inv_le_one_of_one_le₀ hp)
  have he := d.N.away h d.near hz d.far
  rw [abs_of_pos (by positivity), ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    one_mul] at he
  exact ((le_mul_of_one_le_right hr.le hp).trans he).trans (le_add_of_nonneg_left zero_le_one)

variable (s) in
def scale : Budget (Reduction s) := budget (fun t => t.N.e)

variable (s)

lemma radius_mem : (fun t : Reduction s => t.r) ∈ (scale s).growth := by
  obtain ⟨k,hk⟩ := Normal.coeff_bound s
  let w := scale s
  have hm : (fun _ : Reduction s => (s.m : ℝ)) ∈ w.growth :=
    w.bounded s.m (fun _ => (Nat.abs_cast _).le)
  have hc : (fun _ : Reduction s => (2 : ℝ)) ∈ w.growth :=
    w.bounded 2 (fun _ => by norm_num)
  refine w.dominated (w.growth.add_mem w.growth.one_mem
    (w.growth.mul_mem (w.growth.mul_mem (w.growth.mul_mem hc w.size_mem) hm)
      (w.growth.pow_mem w.size_mem k))) ?_
  intro t
  rw [abs_of_pos t.pos]
  exact t.radius_le (pow_nonneg t.N.e.pos.le _) (hk t.N)

lemma inv_mem : (fun t : Reduction s => t.r⁻¹) ∈ (scale s).growth := by
  refine (scale s).bounded (denom s) fun t => ?_
  rw [abs_of_pos (inv_pos.mpr t.pos), ← one_div, div_le_iff₀ t.pos]
  exact t.lower

lemma shear_mem : (fun t : Reduction s => t.l*t.r) ∈ (scale s).growth :=
  (scale s).growth.mul_mem ((scale s).bounded (1/2) (fun t => t.near)) (radius_mem s)

lemma coeff_mem (i : Slot) (k : ℕ) :
    (fun t : Reduction s => (t.forms i).coeff k) ∈ (scale s).growth := by
  obtain ⟨l,h⟩ := Normal.coeff_bound s
  have hf (j : ℕ) :
      (fun t : Reduction s => (t.N.F i).coeff j) ∈ (scale s).growth :=
    ⟨l,fun t => h t.N i j⟩
  exact pack_slice (scale s).growth (s.n i) (fun t => t.N.F i) hf
    (fun t => t.N.eqs.degree i)
    (⟨_,radius_mem s⟩,0) (⟨_,shear_mem s⟩,⟨_,inv_mem s⟩) k

theorem uniform :
    ∃ k : ℕ, ∀ (t : Reduction s) (i : Slot) (l : ℕ), |(t.forms i).coeff l| ≤ t.N.e.W^k := by
  let f (z : Slot × Fin (s.m+1)) (t : Reduction s) := (t.forms z.1).coeff z.2
  obtain ⟨k,hk⟩ := (scale s).uniform f fun z => coeff_mem _ z.1 z.2
  refine ⟨k,fun t i l => ?_⟩
  by_cases hl : l ≤ s.m
  · exact hk (i,⟨l,Nat.lt_succ_of_le hl⟩) t
  · have hh : (t.forms i).natDegree ≤ s.m := (slice_degree ..).trans (s.le_m i)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (t.forms i).natDegree < l), abs_zero]
    exact pow_nonneg t.N.e.pos.le _

end SphericalPoints.Reduction
