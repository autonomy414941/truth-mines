module

public import TruthMines.Results.IntegralTwists.Strips

/-!
# Off-diagonal pairs in a height interval

Either point of a pair may be used for the nonzero coefficient in
the determinant calculation. They cannot both have zero centred
coordinate. This includes pairs for which the extraction factors
are equal.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def Collision (F : ℤ[X]) (k y v : ℕ) (J : ℝ → Prop) (i : ℤ × ℤ) :=
  Side F k i.1 ∧ Side F k i.2 ∧ i.1 ≠ i.2 ∧ ∃ d e : ℤ,
    F.eval i.1 = d * (y : ℤ)^k ∧ F.eval i.2 = e * (v : ℤ)^k ∧
    tag k d = tag k e ∧ J (ht F d)

variable {F : ℤ[X]} {k y v : ℕ} {S : Finset (ℤ × ℤ)} {i : ℤ × ℤ}
  {J : ℝ → Prop} {A C B : ℝ}

lemma ht_eq_of_tag {d e : ℤ} (h : tag k d = tag k e) (F : ℤ[X]) : ht F d = ht F e := by
  have he : |d| = |e| := by rw [← abs_tag k d, h, abs_tag]
  rw [ht,ht,← Int.cast_abs,← Int.cast_abs,he]

lemma Collision.swap (h : Collision F k y v J i) : Collision F k v y J i.swap := by
  obtain ⟨hx,hz,hd,d,e,h₁,h₂,he,hj⟩ := h
  exact ⟨hz,hx,Ne.symm hd,e,d,h₂,h₁,he.symm,ht_eq_of_tag he F ▸ hj⟩

lemma Collision.cross (h : Collision F k y v J i) :
    ∃ u, Sign k u ∧ Cross F k y v u i.1 i.2 := by
  obtain ⟨_,_,_,d,e,h₁,h₂,he,_⟩ := h
  obtain ⟨u,hu,rfl⟩ := tag_eq_iff.mp he
  refine ⟨u,hu,?_⟩
  rw [Cross,h₁,h₂]; ring

private lemma Collision.approx (h : Collision F k y v J i)
    (hu : ∀ x : ℤ, abs (|(coord F x : ℝ)| - A * ht F (F.eval x)) * ht F (F.eval x) ≤ C) :
    ∃ H, J H ∧
      abs (|(coord F i.1 : ℝ)| - A * (H * (y : ℝ)^(exponent F k))) *
        (H * (y : ℝ)^(exponent F k)) ≤ C ∧
      abs (|(coord F i.2 : ℝ)| - A * (H * (v : ℝ)^(exponent F k))) *
        (H * (v : ℝ)^(exponent F k)) ≤ C := by
  obtain ⟨_,_,_,d,e,h₁,h₂,he,hj⟩ := h
  refine ⟨ht F d,hj,?_,?_⟩
  · simpa only [h₁,ht_mul] using hu i.1
  · simpa only [h₂,ht_mul,← ht_eq_of_tag he F] using hu i.2

private lemma with_anchor (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 0 < k)
    (hA : 0 < A) (hC : 0 < C)
    (hu : ∀ x : ℤ, abs (|(coord F x : ℝ)| - A * ht F (F.eval x)) * ht F (F.eval x) ≤ C)
    (hy : 0 < y) (hv : 0 < v) (hb : 1 ≤ B)
    (h : ∀ j ∈ S, Collision F k y v (fun H => B ≤ H ∧ H ≤ 2*B) j)
    (hi : i ∈ S) (hz : coord F i.1 ≠ 0) :
    (#S : ℝ) ≤ ((2 * (4*C*(A+C)) + 1) * (4 * F.natDegree)) *
      distortion ((y : ℝ)^(exponent F k)) ((v : ℝ)^(exponent F k)) := by
  let a := (y : ℝ)^(exponent F k)
  let b := (v : ℝ)^(exponent F k)
  have he := exponent_pos (show 0 < F.natDegree by omega) hk
  have ha : 1 ≤ a := one_le_rpow (by exact_mod_cast hy) he.le
  have hb' : 1 ≤ b := one_le_rpow (by exact_mod_cast hv) he.le
  have hd := distortion_one (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb')
  let M := 4*C*(A+C)*distortion a b
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨G,⟨hG,hG'⟩,hs,ht'⟩ := (h i hi).approx hu
  have hh (j) (hj : j ∈ S) := h j hj
  apply le_trans (determinant_levels hF hn hk.ne' hy hv (P := |coord F i.2|)
    (abs_ne_zero.mpr hz) hm (S := S)
    (fun j hj => ⟨(hh j hj).1,(hh j hj).2.1,(hh j hj).2.2.1⟩)
    (fun j hj => (hh j hj).cross) ?_)
  · change (2*M+1) * _ ≤ _ * distortion a b
    rw [mul_right_comm _ (4 * (F.natDegree : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold M
    linarith
  intro j hj
  obtain ⟨H,⟨hH,hH'⟩,hx,hz'⟩ := (hh j hj).approx hu
  push_cast
  exact determinant_gap hA hC hb ha hb' hH hH' hG hG' hx hz' hs ht'

theorem dyadic_pairs (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ y v : ℕ, 0 < y → 0 < v → ∀ B : ℝ, 1 ≤ B →
      ∀ S : Finset (ℤ × ℤ), (∀ i ∈ S, Collision F k y v (fun H => B ≤ H ∧ H ≤ 2*B) i) →
        (#S : ℝ) ≤ K * distortion ((y : ℝ)^(exponent F k)) ((v : ℝ)^(exponent F k)) := by
  obtain ⟨_,A,C,_,hA,hC,hu⟩ := height_estimates hn
  have hp : (0 : ℝ) < F.natDegree := by exact_mod_cast (show 0 < F.natDegree by omega)
  refine ⟨(2 * (4*C*(A+C)) + 1) * (4 * F.natDegree),by positivity,?_⟩
  intro y v hy hv B hb S h
  rcases S.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · rw [h0,card_empty,Nat.cast_zero,distortion]; positivity
  by_cases hx : coord F i.1 ≠ 0
  · exact with_anchor hF hn hk hA hC (fun x => (hu x).2) hy hv hb h hi hx
  have hz : coord F i.2 ≠ 0 := by
    intro he
    exact (h i hi).2.2.1 (coord_injective (by omega : 0 < F.natDegree)
      ((not_not.mp hx).trans he.symm))
  rw [distortion_comm, ← card_image_of_injective S Prod.swap_injective]
  apply with_anchor hF hn hk hA hC (fun x => (hu x).2) hv hy hb _
    (mem_image_of_mem Prod.swap hi) hz
  intro j hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  exact (h l hl).swap

end IntegralTwists
