module

public import TruthMines.Results.SquarefulTriples.Reflection

/-!
# Primitive coordinates with positive last coordinate
-/

@[expose] public section

namespace SquarefulTriples.Coord

variable {p q : Coord} {k d : ℤ}

def content (p : Coord) : ℕ := Int.gcd p.x (Int.gcd p.y p.z)

lemma dvd_content : d ∣ (p.content : ℤ) ↔ d ∣ p.x ∧ d ∣ p.y ∧ d ∣ p.z := by
  constructor
  · intro h
    have h' := h.trans (Int.gcd_dvd_right _ _)
    exact ⟨h.trans (Int.gcd_dvd_left _ _),h'.trans (Int.gcd_dvd_left _ _),
      h'.trans (Int.gcd_dvd_right _ _)⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact Int.dvd_coe_gcd h₁ (Int.dvd_coe_gcd h₂ h₃)

lemma content_dvd (p : Coord) :
    (p.content : ℤ) ∣ p.x ∧ (p.content : ℤ) ∣ p.y ∧ (p.content : ℤ) ∣ p.z :=
  dvd_content.mp dvd_rfl

lemma content_pos (hz : 0 < p.z) : (0 : ℤ) < p.content := by
  have h := p.content_dvd.2.2
  have h₀ : (p.content : ℤ) ≠ 0 := by
    intro he
    rw [he,zero_dvd_iff] at h
    omega
  omega

def scale (k : ℤ) (p : Coord) : Coord := ⟨k*p.x,k*p.y,k*p.z⟩

lemma scale_mul (k l : ℤ) (p : Coord) : scale k (scale l p) = scale (k*l) p := by
  simp only [scale,mul_assoc]

lemma scale_injective (hk : k ≠ 0) : Function.Injective (scale k) := by
  intro p q h
  obtain ⟨h₁,h₂,h₃⟩ := Coord.mk.inj h
  exact Coord.ext (mul_left_cancel₀ hk h₁) (mul_left_cancel₀ hk h₂) (mul_left_cancel₀ hk h₃)

lemma scale_content (hk : 0 ≤ k) (p : Coord) :
    ((scale k p).content : ℤ) = k*p.content := by
  simp only [scale,content,Int.gcd_mul_left,Nat.cast_mul,Int.natAbs_of_nonneg hk]

def normal (p : Coord) : Coord :=
  ⟨p.x / p.content,p.y / p.content,p.z / p.content⟩

lemma recover (p : Coord) : scale p.content p.normal = p := by
  obtain ⟨h₁,h₂,h₃⟩ := content_dvd p
  exact Coord.ext (Int.mul_ediv_cancel' h₁) (Int.mul_ediv_cancel' h₂) (Int.mul_ediv_cancel' h₃)

lemma normal_pos (hz : 0 < p.z) : 0 < p.normal.z := by
  apply pos_of_mul_pos_right _ (content_pos hz).le
  exact lt_of_lt_of_eq hz (congrArg Coord.z p.recover).symm

lemma normal_primitive (hz : 0 < p.z) : p.normal.content = 1 := by
  have hp := content_pos hz
  have h := scale_content hp.le p.normal
  rw [recover] at h
  exact_mod_cast (mul_left_cancel₀ hp.ne' (h.symm.trans (mul_one _).symm))

lemma primitive_unique {l : ℤ} (hk : 0 < k) (hl : 0 < l)
    (hp : p.content = 1) (hq : q.content = 1) (h : scale k p = scale l q) : p = q := by
  have e : k = l := by
    have he := congrArg (fun w : Coord => (w.content : ℤ)) h
    simp only [scale_content hk.le,scale_content hl.le,hp,hq,Nat.cast_one,mul_one] at he
    exact he
  subst l
  exact scale_injective hk.ne' h

lemma scale_normal (hk : 0 < k) (hz : 0 < p.z) : (scale k p).normal = p.normal := by
  have h : 0 < (scale k p).z := mul_pos hk hz
  apply primitive_unique (content_pos h) (mul_pos hk (content_pos hz))
    (normal_primitive h) (normal_primitive hz)
  rw [recover,← scale_mul,recover]

lemma normal_eq_of_scale (hk : 0 < k) (hz : 0 < p.z) (hp : p.content = 1)
    (h : q = scale k p) : q.normal = p := by
  rw [h,scale_normal hk hz]
  simp [normal,hp]

end SquarefulTriples.Coord
