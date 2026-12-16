import TruthMines.ExponentialRank.Leading
import TruthMines.SharpBias.Reduce

/-! A two-stage reduction. A q-th power in the residual coordinates lowers
the total degree. At fixed total degree we decrease the number of factors
which have not yet been rewritten with residual coordinates. -/

namespace TruthMines.ExponentialRank
open SharpBias Finset Submodule
noncomputable section

variable {K A I P L : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype L] {q k : ℕ} {z : L → A} {U V W H : Submodule K A}

private theorem finished (hq : 1 < q) (hz : ∀ i, z i ∈ V) (hf : ∀ i, z i ^ q ∈ V)
    (hh : H ≤ V) (hu : H ≤ U) (h₁ : 1 ≤ U) {m : ℕ}
    (ih : ∀ n < m, V ^ n ≤ box z q (U ^ k))
    {d : L → ℕ} {j : ℕ} (hj : j ≤ k) (hm : (∑ i, d i) + j = m)
    {p : A} (hp : p ∈ H ^ j) : term z d * p ∈ box z q (U ^ k) := by
  classical
  by_cases hd : ∀ l, d l < q
  · have hm' : H ^ j ≤ U ^ k := (pow_le_pow_left' hu _).trans (pow_le_pow_right' h₁ hj)
    exact mul_mem_mul (lin_mem _ (fun l => (⟨d l, hd l⟩ : Fin q))) (hm' hp)
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  let e := fun l => d l - if l = i then q else 0
  have he : d = fun l => e l + if l = i then q else 0 := by
    funext l
    by_cases hli : l = i <;> simp [e, hli, hi]
  have hw : (∑ l, d l) = (∑ l, e l) + q := by
    conv => lhs; rw [he]
    simp [sum_add_distrib]
  rw [he, bump]
  apply ih ((∑ l, e l) + 1 + j) (by omega)
  rw [pow_add, pow_succ]
  exact mul_mem_mul (mul_mem_mul (scale_prod V hz e) (hf i)) (pow_le_pow_left' hh j hp)

private theorem convert_all (h : ∀ j > k, V ^ j ≤ lin K z * V ^ (j-1))
    (hs : ∀ j, V ^ j ≤ lin K z * V ^ (j-1) ⊔ H ^ j) {m : ℕ}
    (hd : ∀ {d : L → ℕ} {j : ℕ}, j ≤ k → (∑ i, d i) + j = m →
      ∀ {p : A}, p ∈ H ^ j → term z d * p ∈ W)
    (j : ℕ) (d : L → ℕ) (hm : (∑ i, d i) + j = m) {p : A} (hp : p ∈ V ^ j) :
    term z d * p ∈ W := by
  classical
  induction j generalizing p d with
  | zero =>
    exact hd (Nat.zero_le k) hm (by simpa using hp)
  | succ j ih =>
    have step : ∀ v ∈ lin K z * V ^ j, term z d * v ∈ W := by
      intro v hv
      apply stretch _ hv
      intro i w hw
      rw [← mul_assoc, ← pow_one (z i), ← bump]
      apply ih _ _ hw
      simp only [sum_add_distrib]
      simp at hm ⊢
      omega
    by_cases hj : j+1 ≤ k
    · obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp (hs (j+1) hp)
      rw [mul_add]
      exact add_mem (step _ hv) (hd hj hm hw)
    · exact step _ (h _ (lt_of_not_ge hj) hp)

theorem power_box (hq : 1 < q) (hz : ∀ i, z i ∈ V) (hf : ∀ i, z i ^ q ∈ V)
    (hh : H ≤ V) (hu : H ≤ U) (h₁ : 1 ≤ U)
    (h : ∀ j > k, V ^ j ≤ lin K z * V ^ (j-1))
    (hs : ∀ j, V ^ j ≤ lin K z * V ^ (j-1) ⊔ H ^ j) (m : ℕ) :
    V ^ m ≤ box z q (U ^ k) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hp
    simpa [term] using convert_all h hs (m := m) (W := box z q (U ^ k))
      (fun {_} {_} hj hm {_} hp => finished hq hz hf hh hu h₁ ih hj hm hp) m (fun _ => 0) (by simp) hp

end
end TruthMines.ExponentialRank
