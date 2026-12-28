module

public import TruthMines.Results.SquarefulTriples.AtTwo

/-!
# Reading the unit conditions one prime at a time
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} (h : f.Coprime) (s : Roots f.cube)

def rowAt (p : ℕ) := if p ∣ f.c then s.yRow h.cube else s.zRow h.cube

theorem row_good {p : ℕ} (hp : p.Prime) (hd : p ∣ f.weight) : Coord.GoodRow p (rowAt h s p) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := s.row_units h.cube
  have he {t : ℕ} (ht : p ∣ t) : (p : ℤ)^3 ∣ ((↑(t^3) : ℤ)) := by
    exact_mod_cast pow_dvd_pow_of_dvd ht 3
  unfold rowAt
  split
  next hc =>
    refine ⟨by rw [s.norm_y]; exact dvd_mul_of_dvd_right (he hc) _,v,?_⟩
    rw [hv,Int.natCast_dvd_natCast]
    exact fun ht => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,hp.dvd_of_dvd_pow (show p ∣ f.a^3 from ht),hc⟩ h.ac
  next hc =>
    refine ⟨?_,u,?_⟩
    · rw [s.norm_z,neg_mul,dvd_neg]
      rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right hc) with ha|hb
      · exact dvd_mul_of_dvd_left (he ha) _
      · exact dvd_mul_of_dvd_right (he hb) _
    · rw [hu]
      exact fun he => hp.not_dvd_one (by exact_mod_cast he)

theorem clear_iff (u : Coord) :
    f.Clear (s.image h.cube u) ↔
      ∀ p : ℕ, p.Prime → p ∣ f.weight → ¬(p : ℤ) ∣ (rowAt h s p).dot u := by
  unfold Clear
  rw [← and_assoc,← Nat.coprime_mul_iff_right,s.image_z,s.image_y]
  constructor
  · rintro ⟨hz,hy⟩ p hp hd
    unfold rowAt
    split
    next hc =>
      exact fun ht => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp ht,hc⟩ hy
    next hc =>
      exact fun ht => Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,Int.natCast_dvd.mp ht,(hp.dvd_mul.mp hd).resolve_right hc⟩ hz
  · intro hu
    constructor
    · apply Nat.coprime_of_dvd
      intro p hp hx hd
      have hn : ¬p ∣ f.c :=
        fun hc => Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p,hp,hd,hc⟩ (Nat.coprime_mul_iff_left.mpr ⟨h.ac,h.bc⟩)
      have ht := hu p hp (dvd_mul_of_dvd_left hd _)
      simp only [rowAt,hn,ite_false] at ht
      exact ht (Int.natCast_dvd.mpr hx)
    · apply Nat.coprime_of_dvd
      intro p hp hx hd
      have ht := hu p hp (dvd_mul_of_dvd_right hd _)
      simp only [rowAt,hd,ite_true] at ht
      exact ht (Int.natCast_dvd.mpr hx)

end SquarefulTriples.Form
