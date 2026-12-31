module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormMetrics
public import TruthMines.Results.RationalTwists.Pullback

/-!
# Size and fibres of the primitive triples

All estimates use the same height on the full projective line, including
the part of the affine chart where the ratio is very large.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.AbcCounting

variable {F : ℤ[X]} (f : Pullback F) {p : Point}

def regular (p : Point) := prim p ∧ marked f p ≠ 0

lemma reg_primitive (hp : regular f p) : Primitive (triple f p) :=
  primitive_reduce (raw_solution f hp.1 hp.2)

lemma peak_eq (hp : regular f p) : peak (raw f p) = common (raw f p) * peak (triple f p) := by
  rw [← peak_dilate, triple, recover (raw_solution f hp.1 hp.2)]

lemma cast_peak (t : Signed) : (peak t : ℝ) =
    max |(t.1 : ℝ)| (max |(t.2.1 : ℝ)| |(t.2.2 : ℝ)|) := by
  simp [peak]

theorem lower_peak :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, regular f p →
      ht p ^ f.P.natDegree ≤ C * peak (triple f p) := by
  obtain ⟨C,hC,h⟩ := form_lower f.positive f.d_ne
  have hc := content_pos f
  refine ⟨C * (content f : ℝ),by positivity,?_⟩
  intro p hp
  have he : ht p ^ f.P.natDegree ≤ C * (peak (raw f p) : ℝ) := by
    apply (h p (zero_lt_one.trans_le (ht_one hp.1))).trans
    rw [cast_peak,raw,first,last,Int.cast_neg,Int.cast_mul,Int.cast_pow,abs_neg]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (le_max_right ..)) hC.le
  rw [peak_eq f hp,Nat.cast_mul] at he
  rw [mul_assoc]
  apply he.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_dvd hc (common_dvd f hp.1 hp.2))) (by positivity)) hC.le

theorem upper_peak :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Point, regular f p →
      (peak (triple f p) : ℝ) ≤ C * ht p ^ f.P.natDegree := by
  obtain ⟨B,hB,h⟩ := form_upper f.P f.P.natDegree
  refine ⟨1 + (B + |(f.D : ℝ)|),le_add_of_nonneg_right (by positivity),?_⟩
  intro p hp
  have hu : peak (triple f p) ≤ peak (raw f p) := by
    rw [peak_eq f hp]
    exact Nat.le_mul_of_pos_left _ (common_pos (raw_solution f hp.1 hp.2))
  apply (Nat.cast_le (α := ℝ) |>.mpr hu).trans
  have ha : |(first f p : ℝ)| ≤ B * ht p^f.P.natDegree :=
    h p (zero_lt_one.trans_le (ht_one hp.1))
  have hb : |(last f p : ℝ)| ≤ |(f.D : ℝ)| * ht p^f.P.natDegree := by
    rw [last,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _)
      (abs_nonneg _)
  have ht := ht_nonneg p
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (pow_nonneg ht f.P.natDegree))
  rw [cast_peak,raw,Int.cast_sub,Int.cast_neg,abs_neg,add_mul]
  have hi := abs_sub (last f p : ℝ) (first f p : ℝ)
  exact max_le (by linarith [abs_nonneg (last f p : ℝ)]) (max_le
    (by linarith) (by linarith [abs_nonneg (first f p : ℝ)]))

def coverValue (p : Point) := (ratPoly f.P).eval (ratio p) / (f.D : ℚ)

lemma coverValue_eq (hp : regular f p) :
    coverValue f p = (first f p : ℚ) / (last f p : ℚ) := by
  have hb := hp.1.1.ne'
  rw [first,last,form_eval le_rfl hb,Int.cast_mul,Int.cast_pow,coverValue,mul_comm (f.D : ℚ),
    mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast hb))]

lemma value_reduced (hp : regular f p) :
    coverValue f p = (triple f p).1 / (-(triple f p).2.2 : ℚ) := by
  have h := raw_solution f hp.1 hp.2
  have hh : dilate (common (raw f p)) (triple f p) = raw f p := recover h
  have ha : (common (raw f p) : ℤ) * (triple f p).1 = first f p :=
    congrArg (fun u : Signed => u.1) hh
  have hb : (common (raw f p) : ℤ) * (triple f p).2.2 = -last f p :=
    congrArg (fun u : Signed => u.2.2) hh
  have hg := common_pos h
  rw [coverValue_eq f hp,← ha,← neg_eq_iff_eq_neg.mpr hb,Int.cast_mul,Int.cast_neg,
    Int.cast_mul,Int.cast_natCast,← mul_neg,mul_div_mul_left _ _ (by positivity)]

lemma cover_fibres (z : ℚ) (s : Finset Point)
    (h : ∀ p ∈ s, prim p ∧ coverValue f p = z) : #s ≤ f.P.natDegree := by
  let Q := ratPoly f.P - C (z*f.D)
  have hd : Q.natDegree = f.P.natDegree := by
    unfold Q
    rw [natDegree_sub_C,ratPoly_degree]
  have hn : Q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by rw [hd]; exact f.positive)
  have hs : s.image ratio ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨_,he⟩ := h p hp
    rw [coverValue,div_eq_iff (by exact_mod_cast f.d_ne)] at he
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [Q,he]
  have hi : Set.InjOn ratio s := ratio_inj.mono (fun p hp => (h p hp).1)
  rw [← card_image_of_injOn hi]
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((card_roots' Q).trans_eq hd))

end RationalTwists
