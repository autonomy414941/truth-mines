import TruthMines.IntegralTwists.Inputs

/-!
# The signed set of soluble integral twists

There is no bound on either coordinate of the solution. For odd k,
changing the sign of the second coordinate permits both signs of d.
The count of signed twists is then twice the count of distinct labels.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

/-- Signed k-free twists with a nontrivial integral solution. -/
def twists (F : ℤ[X]) (k : ℕ) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => Free k d.natAbs ∧ ∃ x y : ℤ, y ≠ 0 ∧ d*y^k = F.eval x)

def tags (F : ℤ[X]) (k : ℕ) (D : ℝ) := (twists F k D).image (tag k)

def signs (k : ℕ) : ℝ := if Odd k then 2 else 1

lemma signs_pos (k : ℕ) : 0 < signs k := by unfold signs; split <;> norm_num

variable {F : ℤ[X]} {X D : ℝ} {k y : ℕ} {d : ℤ}

lemma mem_twists : d ∈ twists F k D ↔ |(d : ℝ)| ≤ D ∧ Free k d.natAbs ∧
    ∃ x y : ℤ, y ≠ 0 ∧ d*y^k = F.eval x := by rw [twists,mem_filter,mem_box]

private lemma negate_twist (ho : Odd k) (h : d ∈ twists F k D) : -d ∈ twists F k D := by
  obtain ⟨hb,hf,x,z,hz,he⟩ := mem_twists.mp h
  rw [mem_twists, Int.cast_neg,abs_neg,Int.natAbs_neg]
  exact ⟨hb,hf,x,-z,neg_ne_zero.mpr hz,by rw [ho.neg_pow,neg_mul_neg,he]⟩

lemma count_signs (F : ℤ[X]) (k : ℕ) (D : ℝ) :
    (#(twists F k D) : ℝ) = signs k * #(tags F k D) := by
  by_cases ho : Odd k
  · have hp (d : ℤ) (hd : d ∈ tags F k D) : 0 < d ∧ d ∈ twists F k D := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hd
      rw [tag,ite_eq_left ho]
      have hne := Int.natAbs_ne_zero.mp (free_ne_zero (mem_twists.mp he).2.1)
      refine ⟨abs_pos.mpr hne,?_⟩
      rcases le_total 0 e with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact negate_twist ho he
    have hu : twists F k D = tags F k D ∪ (tags F k D).image Neg.neg := by
      ext d
      constructor
      · intro hd
        have h : |d| ∈ tags F k D := by
          exact mem_image.mpr ⟨d,hd,by rw [tag,ite_eq_left ho]⟩
        rcases le_total 0 d with h' | h'
        · exact mem_union_left _ (by rwa [abs_of_nonneg h'] at h)
        · exact mem_union_right _ (mem_image.mpr ⟨_,h,by rw [abs_of_nonpos h',neg_neg]⟩)
      · intro hd
        rcases mem_union.mp hd with h | h
        · exact (hp d h).2
        obtain ⟨e,he,rfl⟩ := mem_image.mp h
        exact negate_twist ho (hp e he).2
    have hj : Disjoint (tags F k D) ((tags F k D).image Neg.neg) := by
      apply disjoint_left.mpr
      intro d hd h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (neg_neg_of_pos (hp e he).1).not_ge (hp _ hd).1.le
    rw [hu,card_union_of_disjoint hj,card_image_of_injective _ neg_injective,
      signs,ite_eq_left ho,Nat.cast_add,two_mul]
  · have hid : tag k = id := by funext d; simp [tag,ho]
    simp [signs,tags,hid,ho]

private lemma normalize_power (k : ℕ) (z : ℤ) :
    ∃ w, Sign k w ∧ z^k = w * (z.natAbs : ℤ)^k := by
  have ha := Int.natAbs_eq z
  rcases ha with h | h
  · exact ⟨1,Or.inl rfl,by rw [one_mul]; exact congrArg (· ^ k) h⟩
  · have he := congrArg (· ^ k) h
    by_cases ho : Odd k
    · exact ⟨-1,Or.inr ⟨ho,rfl⟩,by rw [neg_one_mul,he,ho.neg_pow]⟩
    · exact ⟨1,Or.inl rfl,by rw [one_mul,he,(Nat.not_odd_iff_even.mp ho).neg_pow]⟩

lemma represented (hn : 0 < F.natDegree) (hX : 0 ≤ X)
    (h : d ∈ twists F k (X^F.natDegree)) :
    ∃ y : ℕ, 0 < y ∧ ∃ x ∈ inputs F k X y, label F k y x = tag k d := by
  obtain ⟨hb,hf,x,t,ht',he⟩ := mem_twists.mp h
  obtain ⟨w,hw,hw'⟩ := normalize_power k t
  obtain ⟨z,hs,u,hu,hu'⟩ := on_side hn k x
  let e := u*(w*d)
  have heq : F.eval z = e * (t.natAbs : ℤ)^k := by
    rw [hu',← he,hw']; unfold e; ring
  have hg : tag k d = tag k e :=
    (tag_eq_iff.mpr ⟨w,hw,rfl⟩).trans (tag_eq_iff.mpr ⟨u,hu,rfl⟩)
  have hf' : e.natAbs = d.natAbs := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_natAbs,Int.natCast_natAbs,← abs_tag k d, hg,abs_tag]
  have hy := Int.natAbs_pos.mpr ht'
  refine ⟨t.natAbs,hy,z,(mem_inputs hn hX).mpr ⟨hs,e,?_,?_,heq⟩,(label_eq hy heq).trans hg.symm⟩
  · rwa [hf']
  · rw [← ht_eq_of_tag hg F,ht_le hn hX]; exact hb

lemma collected_subset (hn : 0 < F.natDegree) (hX : 0 ≤ X)
    {Y : Finset ℕ} (hy : ∀ y ∈ Y, 0 < y) :
    collected F k X Y ⊆ tags F k (X^F.natDegree) := by
  intro d hd
  obtain ⟨y,hy',x,hx,rfl⟩ := mem_collected.mp hd
  obtain ⟨_,e,hf,hu,he⟩ := (mem_inputs hn hX).mp hx
  rw [label_eq (hy y hy') he]
  exact mem_image_of_mem _ (mem_twists.mpr ⟨(ht_le hn hX).mp hu,hf,x,y,
    by exact_mod_cast (hy y hy').ne',he.symm⟩)

/-- Use a finite cover by witnesses without imposing any solution height limit. -/
lemma finite_cover (hn : 0 < F.natDegree) (hX : 0 ≤ X) (k : ℕ) :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, 0 < y) ∧ tags F k (X^F.natDegree) = collected F k X Y := by
  have hh (d : ℤ) (hd : d ∈ twists F k (X^F.natDegree)) := represented hn hX hd
  choose! y hy hw using hh
  let Y := (twists F k (X^F.natDegree)).image y
  have hY (m) (hm : m ∈ Y) : 0 < m := by
    obtain ⟨d,h,rfl⟩ := mem_image.mp hm
    exact hy d h
  refine ⟨Y,hY,Subset.antisymm ?_ (collected_subset hn hX hY)⟩
  intro d hd
  obtain ⟨e,h,rfl⟩ := mem_image.mp hd
  exact mem_collected.mpr ⟨y e,mem_image_of_mem _ h,hw e h⟩

end IntegralTwists
