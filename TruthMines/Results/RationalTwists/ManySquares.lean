module

public import TruthMines.Results.RationalTwists.Transport
public import TruthMines.Results.RationalTwists.Sizes

/-!
# An averaged count including all square divisors

Several square divisors of the same form value can occur in a block.
The repeated-prime part controls their weighted sum. We first bound
its distribution by transporting the signed abc estimate, then use
the moment comparison for power divisors.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting UniqueFactorizationMonoid

private lemma save_excess {t : Signed} {g a : ℕ} (h : Supports t (g*a)) :
    productRad t * excess a ≤ g*a := by
  obtain ⟨ha,m,hm⟩ := h
  have hd : productRad t ∣ radical (g*a) := by
    rw [productRad,TruthMines.Core.NumberTheory.ABC.radical_eq]
    exact (radical_dvd_radical hm (pow_ne_zero _ ha.ne')).trans radical_pow_dvd
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.radical_pos _) hd)).trans
    (marked_le (dvd_mul_left ..) ha.ne')

def repeated (F : ℤ[X]) (n : ℕ) (p : Point) : ℝ := excess (form F n p).natAbs

lemma repeated_nonneg (F : ℤ[X]) (n : ℕ) (p : Point) : 0 ≤ repeated F n p := by
  unfold repeated
  positivity

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

theorem nonzero_form (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {p : Point} (hp : regular f p) : form F n p ≠ 0 := by
  obtain ⟨_,_,h⟩ := cover_cost f hn hu
  obtain ⟨_,_,hg⟩ := h p hp
  exact Int.natAbs_ne_zero.mp (Nat.pos_of_mul_pos_left hg.1).ne'

private lemma excess_distribution (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ s : Finset Point,
      (∀ p ∈ s, regular f p ∧ ht p ≤ H) → ∀ Y : ℝ, 0 < Y →
      (∀ p ∈ s, Y ≤ repeated F n p) → (#s : ℝ) * Y ≤ C * H^(2+δ) := by
  obtain ⟨A,hA,h⟩ := count_radicals f hd
  obtain ⟨B,hB,hb⟩ := form_upper F n
  obtain ⟨K,hK,hg⟩ := cover_cost f hn hu
  refine ⟨A*(K*B),by positivity,?_⟩
  intro H hH s hs Y hY hy
  rw [← le_div_iff₀ hY]
  apply (h H (K*B/Y) hH (by positivity) s ?_).trans_eq
  · ring
  intro p hp
  obtain ⟨hr,hh⟩ := hs p hp
  obtain ⟨g,hg',hg''⟩ := hg p hr
  have ht' := zero_lt_one.trans_le (ht_one hr.1)
  have hi := Nat.cast_le (α := ℝ) |>.mpr (save_excess (reduced_support f hr hg''))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at hi
  refine ⟨hr,by linarith,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hY]
  apply (mul_le_mul_of_nonneg_left (hy p hp) (Nat.cast_nonneg _)).trans
  apply (hi.trans (mul_le_mul hg' (hb p ht') (abs_nonneg _) (by positivity))).trans_eq
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel (degree_space f hu)]

theorem square_weight (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ S : Finset (Point × ℕ),
      (∀ z ∈ S, regular f z.1 ∧ ht z.1 ≤ H ∧ z.2^2 ∣ (form F n z.1).natAbs) →
      ∑ z ∈ S, (z.2 : ℝ) ≤ C * H^(2+δ) := by
  let a := 2+δ/2
  have ha : 0 < a := by unfold a; positivity
  let r := (2+δ)/a
  have hr : 1 < r := (one_lt_div ha).mpr (by unfold a; linarith)
  have hs := series_pos hr
  obtain ⟨K,hK,h⟩ := excess_distribution f hn hu (half_pos hd)
  refine ⟨K^r * (series r)^2,by positivity,?_⟩
  intro H hH S hS
  have hH' := zero_lt_one.trans_le hH
  let T := S.image Prod.fst
  have ht (p : Point) (hp : p ∈ T) : regular f p ∧ ht p ≤ H := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact ⟨(hS _ hz).1,(hS _ hz).2.1⟩
  have hm := moment_of_distribution (repeated F n) (repeated_nonneg F n) hr
    (show 0 ≤ K*H^a by positivity) T
    (fun s hsub => h H hH s (fun p hp => ht p (hsub hp)))
  rw [mul_rpow hK.le (by positivity),← rpow_mul hH'.le,
    show a*r = 2+δ from mul_div_cancel₀ _ ha.ne'] at hm
  let ys (p : Point) := (S.image Prod.snd).filter fun y => (p,y) ∈ S
  have hsum : ∑ z ∈ S, (z.2 : ℝ) = ∑ p ∈ T, ∑ y ∈ ys p, (y : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := T) (fun z hz => mem_image_of_mem _ hz)
      (fun z => (z.2 : ℝ))]
    apply sum_congr rfl
    intro p hp
    apply sum_bij' (fun z _ => z.2) (fun y _ => (p,y))
    · rintro ⟨q,y⟩ hz
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
      change q = p at h₂
      subst q
      exact mem_filter.mpr ⟨mem_image_of_mem _ h₁,h₁⟩
    · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩
  rw [hsum]
  apply le_trans _ ((mul_le_mul_of_nonneg_right hm hs.le).trans_eq (by ring))
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  have hne := Int.natAbs_ne_zero.mpr (nonzero_form f hn hu (ht p hp).1)
  simpa only [pow_one,repeated] using power_sum hr (l := 1) Nat.zero_lt_one hne (ys p)
    (fun y hy => (hS (p,y) (mem_filter.mp hy).2).2.2)

end RationalTwists
