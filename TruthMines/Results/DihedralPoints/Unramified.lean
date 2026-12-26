module

public import TruthMines.Results.DihedralPoints.Multiplicity

/-!
# Reduction outside the discriminant

A primitive element cannot become nilpotent modulo a prime away
from twice the discriminant. We only need the norm and trace, so
neither a splitting test nor the maximal order is required.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

namespace DihedralPoints

variable {f : Form} {k d p : ℕ} {v : O f}

lemma scalar_iff : (d : O f) ∣ v ↔ d ∣ v.re.natAbs ∧ d ∣ v.im.natAbs := by
  rw [← Int.natCast_dvd,← Int.natCast_dvd]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨⟨w.re,by simp⟩,⟨w.im,by simp⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨w,hw⟩⟩
    exact ⟨⟨u,w⟩,by ext <;> simp [hu,hw]⟩

lemma scalar_int {a : ℤ} : (d : O f) ∣ (a : O f) ↔ d ∣ a.natAbs := by
  simp [scalar_iff]

lemma cast_coprime (h : Nat.Coprime p d) : IsCoprime (p : O f) (d : O f) := by
  simpa only [map_natCast] using h.isCoprime.map (algebraMap ℤ (O f))

lemma nil_trace (hp : p.Prime) (h : (p : O f) ∣ v^k) : p ∣ 2 * v.re.natAbs := by
  let I : Ideal (O f) := Ideal.span {(p : O f)}
  have hm : v ∈ I.radical :=
    Ideal.mem_radical_iff.mpr ⟨k,Ideal.mem_span_singleton.mpr h⟩
  have hn : star v ∈ I.radical := by
    refine Ideal.mem_radical_iff.mpr ⟨k,Ideal.mem_span_singleton.mpr ?_⟩
    obtain ⟨w,hw⟩ := h
    rw [← star_pow,hw,star_mul,star_natCast]
    exact dvd_mul_left _ _
  have he : v + star v = ((2 * v.re : ℤ) : O f) := by
    ext <;> simp; ring
  obtain ⟨j,hj⟩ := Ideal.mem_radical_iff.mp (I.radical.add_mem hm hn)
  rw [he,← Int.cast_pow] at hj
  have hd := scalar_int.mp (Ideal.mem_span_singleton.mp hj)
  rw [Int.natAbs_pow, Int.natAbs_mul] at hd
  exact hp.dvd_of_dvd_pow hd

def Primitive (v : O f) : Prop := Nat.Coprime v.re.natAbs v.im.natAbs

lemma Primitive.not_nil (hv : Primitive v) (hp : p.Prime)
    (hc : Nat.Coprime p (2 * disc f)) (h : (p : O f) ∣ v^k) : False := by
  have hr := (Nat.coprime_mul_iff_right.mp hc).1.dvd_of_dvd_mul_left (nil_trace hp h)
  have hn : p ∣ N f v := by
    apply hp.dvd_of_dvd_pow (n := k)
    obtain ⟨w,hw⟩ := h
    rw [← N_pow,hw,N_mul,N_nat]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hi := (Nat.coprime_mul_iff_right.mp hc).2.dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_right (dvd_pow hr (by decide : 2 ≠ 0))).mpr hn)
  exact hp.not_dvd_one ((Nat.dvd_gcd hr (hp.dvd_of_dvd_pow hi)).trans (dvd_of_eq hv))

end DihedralPoints
