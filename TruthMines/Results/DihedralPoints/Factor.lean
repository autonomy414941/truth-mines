module

public import TruthMines.Results.DihedralPoints.Height

/-!
# Factoring out the content of a lift
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra Finset

noncomputable section

namespace DihedralPoints

variable {f : Form} {k d : ℕ} {F v : O f} {B : ℝ}

def content (v : O f) := Nat.gcd v.re.natAbs v.im.natAbs

lemma content_pos (h : v ≠ 0) : 0 < content v := by
  by_contra! h0
  have he := Nat.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
  simp at he
  exact h (QuadraticAlgebra.ext he.1 he.2)

lemma content_dvd (v : O f) : (content v : O f) ∣ v :=
  scalar_iff.mpr ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩

lemma content_mul (d : ℕ) (v : O f) : content ((d : O f)*v) = d * content v := by
  simp [content,Int.natAbs_mul,Nat.gcd_mul_left]

lemma factor (h : v ≠ 0) : ∃ w : O f, Primitive w ∧ v = (content v : O f) * w := by
  obtain ⟨w,hw⟩ := content_dvd v
  have hh := congrArg content hw
  rw [content_mul] at hh
  exact ⟨w,Nat.eq_of_mul_eq_mul_left (content_pos h) (hh.symm.trans (mul_one _).symm),hw⟩

lemma Primitive.content_eq (h : Primitive v) (d : ℕ) : content ((d : O f)*v) = d := by
  rw [content_mul,show content v = 1 from h,mul_one]

lemma factor_unique {w : O f} {e : ℕ} (h : Primitive v) (hw : Primitive w)
    (hd : 0 < d) (he : (d : O f)*v = e*w) : d = e ∧ v = w := by
  have hh := congrArg content he
  rw [h.content_eq,hw.content_eq] at hh
  subst e
  apply And.intro rfl
  apply embed_injective f
  have he' := congrArg (embed f) he
  rw [map_mul,map_mul,map_natCast] at he'
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') he'

def Regular (v : O f) : Prop := v.re ≠ 0 ∧ v.im ≠ 0

lemma regular_scale (hd : 0 < d) : Regular ((d : O f)*v) ↔ Regular v := by
  simp [Regular,hd.ne']

lemma Primitive.axis (h : Primitive v) (he : ¬ Regular v) :
    v.re.natAbs ≤ 1 ∧ v.im.natAbs ≤ 1 := by
  unfold Regular at he
  unfold Primitive at h
  by_cases hx : v.re = 0
  · simp [hx] at h
    simp [hx,h]
  · have hy : v.im = 0 := by tauto
    simp [hy] at h
    simp [hy,h]

lemma Lifted.axis (hk : 0 < k) (hF : F ≠ 0) (h : Lifted k B F v)
    (he : ¬ Regular v) :
    v ∈ box f (denom f F) := by
  have hn := h.ne_zero hk hF
  have hp := content_pos hn
  have hd := Nat.le_of_dvd (denom_pos _ hF) (h.divisor hk (content_dvd v))
  obtain ⟨w,hw,e⟩ := factor hn
  rw [e,regular_scale hp] at he
  obtain ⟨hr,hi⟩ := hw.axis he
  have hh (n : ℕ) (hn : n ≤ 1) : content v * n ≤ denom f F :=
    (Nat.mul_le_mul_left _ hn).trans ((mul_one _).le.trans hd)
  have hl : v.re.natAbs ≤ denom f F ∧ v.im.natAbs ≤ denom f F := by
    conv_lhs => rw [e]
    conv_rhs => rw [e]
    simpa [Int.natAbs_mul] using And.intro (hh _ hr) (hh _ hi)
  exact mem_image.mpr ⟨(v.re,v.im),mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),
    mem_Icc.mpr (by dsimp; omega)⟩, rfl⟩

end DihedralPoints
