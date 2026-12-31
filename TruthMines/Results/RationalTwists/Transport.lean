module

public import TruthMines.Results.RationalTwists.Support

/-!
# Counting primitive parameters by the radical of the projected triple

The signed triple estimate is uniform in the allowed ratio between
radical and height. This gives a linear saving in any common lower
bound for the square extraction.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting

variable {F : ℤ[X]} (f : Pullback F)

private lemma transfer_card (s : Finset Point) (h : ∀ p ∈ s, regular f p) :
    #s ≤ f.P.natDegree * #(s.image (triple f)) := by
  apply card_le_mul_card_image
  intro t _
  apply cover_fibres f ((t.1 : ℚ) / -(t.2.2 : ℚ))
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact ⟨(h p hp).1,by rw [value_reduced f (h p hp),he]⟩

theorem count_radicals {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H U : ℝ, 1 ≤ H → 0 < U → ∀ s : Finset Point,
      (∀ p ∈ s, regular f p ∧ ht p ≤ 2*H ∧
        (productRad (triple f p) : ℝ) ≤ U * ht p^(f.P.natDegree+2)) →
      (#s : ℝ) ≤ C * H^(2+δ) * U := by
  let m := f.P.natDegree
  have hm : 0 < m := f.positive
  have hm' : (0:ℝ) < m := by positivity
  let ε := δ / (m : ℝ)
  obtain ⟨A,hA,h₁⟩ := upper_peak f
  obtain ⟨B,hB,h₂⟩ := lower_peak f
  obtain ⟨C,hC,h₃⟩ := signed_count ε (by unfold ε; positivity)
  have ha := zero_lt_one.trans_le hA
  refine ⟨m * C * (A * 2^m)^ε * B * 4,by positivity,?_⟩
  intro H U hH hU s hs
  have hp := zero_lt_one.trans_le hH
  have hb : 1 ≤ A * (2*H)^m := one_le_mul_of_one_le_of_one_le hA
    (one_le_pow₀ (by linarith : 1 ≤ 2*H))
  have hg (p : Point) (h : p ∈ s) := (hs p h).1
  apply (Nat.cast_le (α := ℝ) |>.mpr (transfer_card f s hg)).trans
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (h₃ _ (U*B*(2*H)^2) hb (by positivity) (s.image (triple f)) ?_)
    (Nat.cast_nonneg _))
  · rw [mul_pow (2:ℝ) H m,← mul_assoc A,mul_rpow (by positivity) (by positivity),
      ← rpow_natCast_mul hp.le,show (m : ℝ)*ε = δ by unfold ε; field_simp,
      rpow_add hp,rpow_two]
    unfold m
    ring_nf
    exact le_rfl
  · intro t ht
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ht
    obtain ⟨h,hq,hr⟩ := hs p hp'
    have hh := ht_nonneg p
    refine ⟨reg_primitive f h,(h₁ p h).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hq _) ha.le),hr.trans ?_⟩
    rw [pow_add]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (h₂ p h) (pow_le_pow_left₀ hh hq 2)
      (by positivity) (by positivity)) hU.le).trans_eq
    ring

private lemma save_square {t : Signed} {g y a : ℕ} (h : Supports t (g*a)) (hy : y^2 ∣ a) :
    productRad t * y ≤ g*a := by
  obtain ⟨b,hb⟩ := hy
  subst a
  have hg := Nat.pos_of_mul_pos_left h.1
  have hx : 0 < g := Nat.pos_of_mul_pos_right h.1
  have hy' := Nat.pos_of_mul_pos_right hg
  have hz : 0 < y := Nat.pos_of_ne_zero (fun e => by simp [e] at hy')
  have hb := Nat.pos_of_mul_pos_left hg
  have hc : Supports t (g*(y*b)) := h.enlarge (k := 2) (by positivity) (by
    rw [mul_pow,mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ (by decide)) (mul_dvd_mul_left _ (dvd_pow_self _ (by decide))))
  exact (Nat.mul_le_mul_right y hc.rad_le).trans_eq (by ring)

variable {n : ℕ}

theorem count_extractions (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H U : ℝ, 1 ≤ H → 0 < U → ∀ s : Finset Point,
      (∀ p ∈ s, regular f p ∧ ht p ≤ 2*H ∧ ∃ y : ℕ, 0 < y ∧
        y^2 ∣ (form F n p).natAbs ∧ |(form F n p : ℝ)| ≤ U * ht p^n * y) →
      (#s : ℝ) ≤ C * H^(2+δ) * U := by
  obtain ⟨C,hC,h⟩ := count_radicals f hd
  obtain ⟨K,hK,hg⟩ := cover_cost f hn hu
  refine ⟨C*K,by positivity,?_⟩
  intro H U hH hU s hs
  apply le_trans (h H (K*U) hH (by positivity) s ?_) (le_of_eq (by ring))
  intro p hp
  obtain ⟨hr,hh,y,hy,hv,hb⟩ := hs p hp
  obtain ⟨g,hg',hg''⟩ := hg p hr
  have hi := Nat.cast_le (α := ℝ) |>.mpr (save_square (reduced_support f hr hg'') hv)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at hi
  refine ⟨hr,hh,?_⟩
  have hnon := ht_nonneg p
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hy)
  apply (hi.trans (mul_le_mul hg' hb (abs_nonneg _) (by positivity))).trans_eq
  rw [show K * ht p^(f.P.natDegree+2-n) * (U * ht p^n * y) =
      K * U * (ht p^(f.P.natDegree+2-n) * ht p^n) * y by ring,← pow_add,
      Nat.sub_add_cancel (degree_space f hu)]

end RationalTwists
