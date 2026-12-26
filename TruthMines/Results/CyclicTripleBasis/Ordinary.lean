module

public import TruthMines.Results.CyclicTripleBasis.Observations

/-! # Decoding triples with zero or one special label -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis.Encoding

variable {N p : ℕ} {a b c : ℤ} {u v w x y z : Fin N}

private lemma div2
    (he : (((a * dig u : ℤ) : ZMod p) - (a * dig x : ℤ)) +
       (((b * dig v : ℤ) : ZMod p) - (b * dig y : ℤ)) = 0) :
    (p : ℤ) ∣ a * delta u x + b * delta v y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [delta, mul_sub, Int.cast_add, Int.cast_sub] using he

private lemma div3
    (he : (((a * dig u : ℤ) : ZMod p) - (a * dig x : ℤ)) +
       (((b * dig v : ℤ) : ZMod p) - (b * dig y : ℤ)) +
       (((c * dig w : ℤ) : ZMod p) - (c * dig z : ℤ)) = 0) :
    (p : ℤ) ∣ a * delta u x + b * delta v y + c * delta w z := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [delta, mul_sub, Int.cast_add, Int.cast_sub] using he

section

variable {T : Type} {L K C R : ℕ} {q : T} (E : Encoding q L K C R)

lemma agree_all {u v z x y r : E.U} (h : ∀ t, E.Agree u v z x y r t) :
    (u, v, z) = (x, y, r) :=
  Prod.ext (funext fun t => (h t).1)
    (Prod.ext (funext fun t => (h t).2.1) (funext fun t => (h t).2.2))

theorem ordinary_inj (i j k : T) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (sums E.points (.inr i) (.inr j) (.inr k)) := by
  rintro ⟨u, v, z⟩ ⟨x, y, r⟩ he
  have H := collision_of_sum he
  apply E.agree_all
  apply Stage.forward
  intro t ht
  obtain ⟨f, hf⟩ := Stage.prev_surjective t
  have h₁ := H.first t ht
  rw [gap_ord, gap_ord, gap_ord] at h₁
  have h₂ := H.second t
  simp only [second] at h₂
  have h₃ := H.high f
  simp only [high_ord, hf] at h₃
  have hh := tri_decode E.s _ _ _ (E.tri_fits t i j k hij hik hjk)
    (E.prime (.inr (.inl t))).row (E.prime (.inl f)).row
    _ _ _ (delta_small (u t) (x t)) (delta_small (v t) (y t)) (delta_small (z t) (r t))
    h₁ (div3 h₂) (div3 h₃)
  simpa [Agree] using hh

theorem one_special_inj (b : Bool) (i j : T) (hij : i ≠ j) :
    Function.Injective (sums E.points (.inl b) (.inr i) (.inr j)) := by
  rintro ⟨u, v, z⟩ ⟨x, y, r⟩ he
  have H := collision_of_sum he
  obtain ⟨s, hi, hj⟩ := E.a.start i j
  apply E.agree_all
  apply Stage.around s
  intro t hp ht
  have hu : u t = x t := by
    have hh := H.high t
    simp only [high_special, high_ord] at hh
    apply E.instant_inj t b
    apply sub_eq_zero.mp
    rcases hp with ⟨_, hv, hz⟩ | he
    · simpa only [hv, hz, sub_self, add_zero] using hh
    · simpa only [he, hi, hj, zero_mul, sub_self, add_zero] using hh
  have h₁ := H.first t ht
  rw [gap_ord, gap_ord, show E.gap t (.inl b) u x = 0 from by simp [gap, hu],
    zero_add] at h₁
  have h₂ := H.second t
  simp only [second, sub_self, zero_add] at h₂
  have hh := pair_decode E.s _ _ (E.pair_fits t i j hij) (E.prime (.inr (.inl t))).row
    _ _ (delta_small (v t) (y t)) (delta_small (z t) (r t)) h₁ (div2 h₂)
  exact ⟨hu, delta_zero.mp hh.1, delta_zero.mp hh.2⟩

end

end TruthMines.Results.CyclicTripleBasis.Encoding
