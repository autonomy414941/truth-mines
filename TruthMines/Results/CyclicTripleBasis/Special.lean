module

public import TruthMines.Results.CyclicTripleBasis.Ordinary

/-! # Decoding triples with both special labels -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis.Encoding

variable {T : Type} {L K C R : ℕ} {w : T} (E : Encoding w L K C R)

private lemma starter_decode (j : Fin (K+1)) (u v x y : Fin E.s.N)
    (h₁ : (E.starter j : ℤ) ∣ delta u x + delta v y)
    (h₂ : ((dig u : ZMod (E.high (.inr j))) - (dig x : ℤ)) +
      (((2 * dig v : ℤ) : ZMod (E.high (.inr j))) - (2 * dig y : ℤ)) = 0) :
    u = x ∧ v = y := by
  have h : Fit E.s (pairMat startX startY) (E.starter j) :=
    ⟨by norm_num [pair_det, startX, startY], E.bound.start, Or.inl (E.prime _).row⟩
  have hh := pair_decode E.s _ _ h (E.prime (.inl (.inr j))).row
    _ _ (delta_small u x) (delta_small v y)
    (by simpa only [startX, startY, one_mul] using h₁)
    (by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [startX, startY, one_mul, delta, mul_sub, Int.cast_add, Int.cast_sub] using h₂)
  simpa using hh

theorem two_special (i : T) {u v z x y r : E.U} (huv : ∀ t, u t ≠ v t)
    (he : sums E.points (.inl true) (.inl false) (.inr i) (u, v, z) =
      sums E.points (.inl true) (.inl false) (.inr i) (x, y, r)) :
    (u, v, z) = (x, y, r) := by
  have H := collision_of_sum he
  have hz : z = r := by
    ext t : 1
    have hh := H.second t
    simp only [second, sub_self, zero_add] at hh
    exact single_decode (E.a.visible t i) ((E.bound.aux t i).trans_lt (E.prime_gt _))
      (E.prime (.inr (.inl t))).1 (E.prime _).above.le hh
  subst r
  apply E.agree_all
  apply Stage.forward
  intro t ht
  have h₁ := H.first t ht
  rw [show E.gap t (.inr i) z z = 0 from sub_self _, add_zero] at h₁
  have h₂ := H.high t
  simp only [sub_self, add_zero, high_special] at h₂
  suffices u t = x t ∧ v t = y t from ⟨this.1, this.2, rfl⟩
  cases t with
  | inl l =>
    apply (E.graph (.inl l)).recover _ _ _ _ (huv _)
    · simp only [gap, first, Sum.elim_inl, neg_one_mul, neg_sub_neg] at h₁
      rw [sub_eq_add_neg (delta _ _) (delta _ _)]
      unfold delta
      rw [neg_sub]
      exact h₁
    · simp only [instant, neg_sub_neg] at h₂
      rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub]
      exact h₂
  | inr j =>
    apply E.starter_decode j
    · simpa only [gap, first, Sum.elim_inr, one_mul, low, delta] using h₁
    · exact h₂

private lemma omit_one {n : ℕ} (x : Fin n) : ∃ f : Fin (n - 1) ↪ Fin n, ∀ i, x ≠ f i := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ k => exact ⟨x.succAboveEmb, x.ne_succAbove⟩

abbrev digits (L K : ℕ) := (L + 1) + (K + 1)

lemma card_U : Fintype.card E.U = E.s.N ^ digits L K := by
  simp [U, Fintype.card_sum, Stage, digits]

theorem two_count (i : T) :
    (E.s.N - 1) ^ (digits L K * 3) ≤ sumCount E.points (.inl true) (.inl false) (.inr i) := by
  choose f hf using fun x : Fin E.s.N => omit_one x
  let V := Stage L K → Fin (E.s.N - 1)
  let g (x : E.U × V × E.U) : E.U × E.U × E.U :=
    (x.1, fun t => f (x.1 t) (x.2.1 t), x.2.2)
  have hg : Function.Injective (sums E.points (.inl true) (.inl false) (.inr i) ∘ g) := by
    rintro ⟨u, v, z⟩ ⟨x, y, r⟩ he
    have H := E.two_special i (u := u) (v := fun t => f (u t) (v t)) (z := z)
      (x := x) (y := fun t => f (x t) (y t)) (r := r) (fun t => hf _ _) he
    rw [Prod.mk.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, h, rfl⟩ := H
    have hv : v = y := funext fun t => (f _).injective (congrFun h t)
    rw [hv]
  apply le_trans _ (outputs_lower g hg)
  have hV : Fintype.card V = (E.s.N - 1) ^ digits L K := by
    simp [V, Fintype.card_sum, Stage, digits]
  rw [Fintype.card_prod, Fintype.card_prod, hV, E.card_U, pow_mul,
    pow_succ' _ 2, pow_two]
  gcongr <;> omega

end TruthMines.Results.CyclicTripleBasis.Encoding
