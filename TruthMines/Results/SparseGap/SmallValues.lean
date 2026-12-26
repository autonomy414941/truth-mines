module

public import TruthMines.Results.SparseGap.Derivative

/-!
# A uniform small-value estimate for a finite exponential sum

A smooth variant of W. Lawton's induction on the number of frequencies.
Choose the endpoint to eliminate so that a designated large coefficient
survives with magnitude at least one.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Finset Real Core.NumberTheory.MahlerMeasure.LogKernel
open scoped ComplexConjugate

variable {ι : Type*} {s : Finset ι} {a : ι → ℕ} {c : ι → ℂ} {i : ι}

private lemma shift_left {l : ℕ} (h : ∀ j ∈ s, l ≤ a j) (c : ι → ℂ) (t : ℝ) :
    ‖wave s (fun j ↦ a j - l) c t‖ = ‖wave s a c t‖ := by
  have he : turn t ^ l * wave s (fun j ↦ a j - l) c t = wave s a c t := by
    rw [wave,wave,mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (h j hj)]
  simpa only [norm_mul,norm_pow,norm_turn,one_pow,one_mul] using congrArg (‖·‖) he

private lemma shift_right {l : ℕ} (h : ∀ j ∈ s, a j ≤ l) (c : ι → ℂ) (t : ℝ) :
    ‖wave s (fun j ↦ l - a j) (fun j ↦ conj (c j)) t‖ = ‖wave s a c t‖ := by
  have he : wave s (fun j ↦ l - a j) (fun j ↦ conj (c j)) t =
      turn t ^ l * conj (wave s a c t) := by
    rw [wave,wave,map_sum,mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have ht : turn t * conj (turn t) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_turn,one_pow,Complex.ofReal_one]
    rw [map_mul,map_pow,mul_left_comm]
    congr 1
    rw [← Nat.sub_add_cancel (h j hj),Nat.add_sub_cancel,pow_add,mul_assoc,
      ← mul_pow,ht,one_pow,mul_one]
  rw [he,norm_mul,norm_pow,norm_turn,one_pow,one_mul,Complex.norm_conj]

private lemma orient (ha : Set.InjOn a s) (hi : i ∈ s) (hc : 1 ≤ ‖c i‖)
    (hs : 1 < #s) :
    ∃ (d : ℕ) (j : ι) (b : ι → ℕ) (v : ι → ℂ), 0 < d ∧ j ∈ s ∧ i ≠ j ∧
      b j = 0 ∧ (∀ x ∈ s, b x ≤ d) ∧ Set.InjOn b s ∧
      1 ≤ ‖normalized d b v i‖ ∧ ∀ t, ‖wave s b v t‖ = ‖wave s a c t‖ := by
  obtain ⟨l,hl,hlo⟩ := s.exists_min_image a ⟨i,hi⟩
  obtain ⟨u,hu,hhi⟩ := s.exists_max_image a ⟨i,hi⟩
  have hd : 0 < a u - a l := by
    by_contra! h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
    exact hxy (ha hx hy (by have := hlo x hx; have := hhi x hx
                            have := hlo y hy; have := hhi y hy; omega))
  let d := a u - a l
  have hnorm (b : ι → ℕ) (v : ι → ℂ) (hv : 1 ≤ ‖v i‖) (hb : d ≤ 2*b i) :
      1 ≤ ‖normalized d b v i‖ := by
    have h1 : (d : ℝ) ≤ 2*b i := by exact_mod_cast hb
    have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ (b i : ℝ)) hv
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [norm_normalized]
    field_simp
    linarith
  by_cases hn : d ≤ 2*(a i - a l)
  · refine ⟨d,l,fun x ↦ a x - a l,c,hd,hl,?_,Nat.sub_self _,?_,?_,
      hnorm _ _ hc hn,shift_left hlo c⟩
    · rintro rfl
      unfold d at hn
      omega
    · exact fun x hx ↦ Nat.sub_le_sub_right (hhi x hx) _
    · intro x hx y hy he
      apply ha hx hy
      change a x - a l = a y - a l at he
      have := hlo x hx
      have := hlo y hy
      omega
  · have hb : d ≤ 2*(a u - a i) := by unfold d at *; omega
    refine ⟨d,u,fun x ↦ a u - a x,fun x ↦ conj (c x),hd,hu,?_,Nat.sub_self _,?_,?_,
      hnorm _ _ (by simpa) hb,shift_right hhi c⟩
    · rintro rfl
      unfold d at hb
      omega
    · exact fun x hx ↦ Nat.sub_le_sub_left (hlo x hx) _
    · intro x hx y hy he
      apply ha hx hy
      change a u - a x = a u - a y at he
      have := hhi x hx
      have := hhi y hy
      omega


private lemma weight_step {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (x y : ℝ) (hy : 0 ≤ y) :
    weight r x ≤ weight u y + (1/u) * (weight r x * y) := by
  have hw : weight r x ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have he : 1 - weight u y ≤ y/u := by
    unfold weight
    field_simp
    nlinarith [mul_nonneg hy (sq_nonneg (u-y)),mul_nonneg hy (sq_nonneg u)]
  rw [show y/u = 1/u*y by ring] at he
  linarith only [mul_le_mul_of_nonneg_left he (weight_nonneg r x),
    mul_le_of_le_one_left (weight_nonneg u y) hw]

private lemma base_weight {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (a : ι → ℕ) (hc : 1 ≤ ‖c i‖) :
    avg (fun t ↦ weight r ‖wave {i} a c t‖) ≤ 12*r := by
  have he (t : ℝ) : ‖wave {i} a c t‖ = ‖c i‖ := by
    simp [wave,norm_turn]
  simp_rw [he]
  rw [avg_const,weight,div_le_iff₀ (by positivity)]
  have hh : 1 ≤ r^2 + ‖c i‖^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hh hr.le]

/-- At scale r^k the average of the regularized indicator is at most 12kr. -/
theorem small_values (ha : Set.InjOn a s) (hi : i ∈ s) (hc : 1 ≤ ‖c i‖)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    avg (fun t ↦ weight (r^#s) ‖wave s a c t‖) ≤ 12 * (#s : ℝ) * r := by
  classical
  induction hn : #s using Nat.strong_induction_on generalizing s a c with
  | h n ih =>
    by_cases hs : 1 < #s
    · obtain ⟨d,j,b,v,hd,hj,hij,hb,hb',hib,hnv,he⟩ := orient ha hi hc hs
      let F := wave s b v
      let G := wave (s.erase j) b (normalized d b v)
      have hF : Continuous F := wave_cont _ _ _
      have hG : Continuous G := wave_cont _ _ _
      have hcard : #(s.erase j) + 1 = n := (card_erase_add_one hj).trans hn
      let u := r ^ #(s.erase j)
      have hu : 0 < u := by unfold u; positivity
      have hlt : 0 < r^n := by positivity
      have hw : Continuous (fun t ↦ weight (r^n) ‖F t‖) := weight_cont hlt hF.norm
      have hw' : Continuous (fun t ↦ weight u ‖G t‖) := weight_cont hu hG.norm
      have hprod : Continuous (fun t ↦ weight (r^n) ‖F t‖ * ‖G t‖) := hw.mul hG.norm
      have hsub : avg (fun t ↦ weight u ‖G t‖) ≤ 12 * (#(s.erase j) : ℝ) * r :=
        ih _ (by omega) (hib.mono (erase_subset _ _)) (mem_erase.mpr ⟨hij,hi⟩) hnv rfl
      have hder : avg (fun t ↦ weight (r^n) ‖F t‖ * ‖G t‖) ≤ 12*(r^n) :=
        normalized_variation hb' hb hd hlt v
      simp_rw [← he]
      refine (avg_mono hw (hw'.add (continuous_const.mul hprod))
        (fun t ↦ weight_step hlt hu _ _ (norm_nonneg _))).trans ?_
      refine (avg_add hw' (continuous_const.mul hprod)).le.trans ?_
      change _ + avg (fun t ↦ 1/u * (weight (r^n) ‖F t‖ * ‖G t‖)) ≤ _
      rw [avg_mul]
      refine (add_le_add hsub (mul_le_mul_of_nonneg_left hder
        (by positivity : 0 ≤ 1/u))).trans ?_
      rw [← hcard,pow_succ,Nat.cast_succ]
      change _ + 1/u * (12 * (u*r)) ≤ _
      field_simp
      nlinarith
    · have h1 : #s = 1 := le_antisymm (by omega) (card_pos.mpr ⟨i,hi⟩)
      obtain ⟨j,rfl⟩ := card_eq_one.mp h1
      obtain rfl := mem_singleton.mp hi
      rw [← hn,card_singleton,pow_one,Nat.cast_one,mul_one]
      exact base_weight hr hr' a hc


end TruthMines.Results.SparseGap
