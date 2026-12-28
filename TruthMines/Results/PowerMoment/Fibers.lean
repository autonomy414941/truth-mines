module

public import TruthMines.Results.PowerMoment.Curves

/-! # Coordinate fibers inside a large residue class -/

@[expose] public section

open Filter Real Finset
open scoped Classical
noncomputable section
namespace PowerMoment

lemma fibers {k : ℕ} (hk : 3 ≤ k) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {s : Finset Triple} {n : ℕ},
      (∀ x ∈ s, Box (X^K) x ∧ sumPow k x = n) → ∀ i t, #{x ∈ s | x i = t} ≤ X := by
  obtain ⟨A,hA,h⟩ := curve_bound (K*k + K*k + 1) (by norm_num : (0:ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (A^2))] with X hx ha s n hs i t
  have hx' : 1 ≤ X := by omega
  have ha' := (le_sqrt hA.le (by positivity)).mpr ha
  have hb' : A * (X:ℝ)^(1/2:ℝ) ≤ X := by
    rw [← sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right ha' (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))
  let e := Equiv.swap (0:J) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  let u := s.filter fun x => x i = t
  have hp (x) (hx : x ∈ u) : x (e 0) = t := by rw [he]; exact (mem_filter.mp hx).2
  have hb (x) (hx : x ∈ u) := (hs x (mem_filter.mp hx).1).1
  have hg (x) (hx : x ∈ u) : x (e 1)^k+x (e 2)^k = n-t^k := by
    have hu : ∑ j, x (e j)^k = n :=
      (Equiv.sum_comp e (fun j => x j^k)).trans (hs _ (mem_filter.mp hx).1).2
    rw [Fin.sum_univ_three,hp x hx] at hu
    omega
  by_cases h : u.Nonempty
  · obtain ⟨x,hx⟩ := h
    let m := n-t^k
    have hm : 0 < m := by
      unfold m
      rw [← hg x hx]
      have := (hb x hx (e 1)).1
      positivity
    have hu : m ≤ 2*(X^K)^k := by
      unfold m
      rw [← hg x hx,two_mul]
      exact add_le_add (Nat.pow_le_pow_left (hb _ hx _).2 _) (Nat.pow_le_pow_left (hb _ hx _).2 _)
    have hM : m * (X^K)^k ≤ X^(K*k+K*k+1) := by
      rw [pow_succ,pow_add,pow_mul]
      exact (Nat.mul_le_mul_right _ hu).trans (by rw [mul_assoc,mul_comm 2]; gcongr)
    have hD : 1*1*m ≤ X^(K*k+K*k+1) := by
      rw [one_mul,one_mul]
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hM
    let f (z : Triple) : Triple := ![z (e 1),z (e 2),1]
    have hi : Set.InjOn f u := by
      intro z hz w hw h
      funext j
      obtain ⟨j,rfl⟩ := e.surjective j
      fin_cases j
      · exact (hp z hz).trans (hp w hw).symm
      · exact congrFun h 0
      · exact congrFun h 1
    change #u ≤ _
    rw [← card_image_iff.mpr hi]
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans (h hk (by decide) (by decide) hm (by omega) hD hM _ ?_) hb'
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine ⟨?_,fun d hd => Nat.eq_one_of_dvd_one (hd 2),?_⟩
    · intro j
      fin_cases j
      · exact hb w hw (e 1)
      · exact hb w hw (e 2)
      · exact ⟨one_pos,one_le_pow₀ hx'⟩
    · simpa [Curve,f,m] using hg w hw
  · change #u ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

end PowerMoment
