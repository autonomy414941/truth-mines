module

public import TruthMines.Results.RadoBoundedness.SubsetSumRadical

/-! # Primitive abc triples from a signed pair -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.PrimitiveAbcPair
open UniqueFactorizationMonoid

private def pairHeight (a b : ℤ) : ℕ :=
  let g := a.natAbs.gcd b.natAbs
  max (a.natAbs/g) (max (b.natAbs/g) ((a+b).natAbs/g))

private theorem divides_sum (a b : ℤ) : a.natAbs.gcd b.natAbs ∣ (a+b).natAbs :=
  Int.natCast_dvd.mp (dvd_add (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))

private theorem reduced_pair {a b : ℤ} {N : ℕ} (ha : a≠0) (hb : b≠0) (hs : a+b≠0)
    (hN : N≠0) (hd : a.natAbs*b.natAbs*(a+b).natAbs ∣ N) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧ x+y=pairHeight a b ∧
      radical (x*y*(x+y)) ≤ radical N := by
  let g := a.natAbs.gcd b.natAbs
  let x := a.natAbs/g
  let y := b.natAbs/g
  let w := (a+b).natAbs/g
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b.natAbs := Nat.gcd_dvd_right _ _
  have hgs : g ∣ (a+b).natAbs := divides_sum _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  have hx : 0<x := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hga) hg
  have hy : 0<y := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hgb) hg
  have hw : 0<w := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hgs) hg
  have hxr : g*x=a.natAbs := Nat.mul_div_cancel' hga
  have hyr : g*y=b.natAbs := Nat.mul_div_cancel' hgb
  have hwr : g*w=(a+b).natAbs := Nat.mul_div_cancel' hgs
  have hsum : x+y=w ∨ x+w=y ∨ y+w=x := by
    have h : a.natAbs+b.natAbs=(a+b).natAbs ∨ a.natAbs+(a+b).natAbs=b.natAbs ∨
        b.natAbs+(a+b).natAbs=a.natAbs := by omega
    rwa [←hxr,←hyr,←hwr,←Nat.mul_add,←Nat.mul_add,←Nat.mul_add,
      mul_right_inj' hg.ne',mul_right_inj' hg.ne',mul_right_inj' hg.ne'] at h
  have hr := Nat.le_of_dvd (Nat.radical_pos N) (radical_dvd_radical
    ((Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hga) (Nat.div_dvd_of_dvd hgb))
      (Nat.div_dvd_of_dvd hgs)).trans hd) hN)
  have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  change radical (x*y*w) ≤ radical N at hr
  change ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧ u+v=max x (max y w) ∧ _
  rcases hsum with h | h | h
  · exact ⟨x,y,hx,hy,hc,by omega,by rwa [h]⟩
  · exact ⟨x,w,hx,hw,(Nat.coprime_add_iff_right (dvd_refl x)).mp (h ▸ hc),by omega,
      by simpa only [h,mul_comm,mul_left_comm,mul_assoc] using hr⟩
  · exact ⟨y,w,hy,hw,(Nat.coprime_add_iff_right (dvd_refl y)).mp (h ▸ hc.symm),by omega,
      by simpa only [h,mul_comm,mul_left_comm,mul_assoc] using hr⟩

/-- Reduce a signed pair to a positive primitive abc sum. The larger input
magnitude is at most the common factor times the reduced height. -/
theorem reduced_abc_with_height {a b : ℤ} {N : ℕ} (ha : a≠0) (hb : b≠0) (hs : a+b≠0)
    (hN : N≠0) (hd : a.natAbs*b.natAbs*(a+b).natAbs ∣ N) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧
      max a.natAbs b.natAbs ≤ a.natAbs.gcd b.natAbs*(x+y) ∧
      radical (x*y*(x+y)) ≤ radical N := by
  obtain ⟨x,y,hx,hy,hc,he,hr⟩ := reduced_pair ha hb hs hN hd
  refine ⟨x,y,hx,hy,hc,?_,hr⟩
  rw [he]
  have side {u g K : ℕ} (h : g ∣ u) (hk : u/g≤K) : u≤g*K :=
    (Nat.mul_div_cancel' h) ▸ Nat.mul_le_mul_left g hk
  exact max_le (side (Nat.gcd_dvd_left ..) (le_max_left ..))
    (side (Nat.gcd_dvd_right ..) ((le_max_left ..).trans (le_max_right ..)))

end TruthMines.RadoBoundedness.PrimitiveAbcPair
