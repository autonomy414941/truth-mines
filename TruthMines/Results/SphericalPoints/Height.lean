module

public import TruthMines.Results.SphericalPoints.Chart

/-!
# Discrete homogeneous height
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

lemma liftVec_ne (K : Type*) [CommRing K] [CharZero K] {u : ℤ × ℤ} (h : u ≠ 0) :
    liftVec K u ≠ 0 := by
  intro hx
  apply h
  exact Prod.ext (Int.cast_eq_zero.mp (congrArg Prod.fst hx))
    (Int.cast_eq_zero.mp (congrArg Prod.snd hx))

lemma Signature.p_le_m (s : Signature) (i : Slot) : s.p i ≤ s.m :=
  (Nat.le_mul_of_pos_left _ (s.npos i)).trans_eq (s.product i)

lemma Signature.mpos (s : Signature) : 0 < s.m := lt_of_lt_of_le (by decide : 0 < 4) s.hm

lemma height_smul (s : Signature) (e : Equation) (F : Slot → ℝ[X])
    (u : ℝ × ℝ) (r : ℝ) :
    height s e (coords s F (r*u.1,r*u.2)) = |r|^s.m * height s e (coords s F u) := by
  apply le_antisymm
  · apply height_le.mpr
    intro i
    rw [term_smul]
    exact mul_le_mul_of_nonneg_left (term_le _ _ _ i) (by positivity)
  obtain ⟨i,hi⟩ := exists_max s e (coords s F u)
  rw [← hi, ← term_smul]
  apply term_le

namespace Chart

variable {s : Signature} {e : Equation} (f : Chart s e)

def H (u : ℤ × ℤ) := height s e (coords s (f.over ℝ) (liftVec ℝ u))

lemma H_pos {u : ℤ × ℤ} (hu : u ≠ 0) : 0 < f.H u := by
  obtain ⟨v,hv⟩ := complete_field (liftVec_ne ℝ hu)
  obtain ⟨i,hi⟩ := not_forall.mp
    ((f.identities ℝ).no_base e.real_ne (f.nonzero ℝ) hv)
  refine lt_of_lt_of_le ?_ (term_le _ _ _ i)
  exact mul_pos (abs_pos.mpr (e.real_ne i)) (pow_pos (abs_pos.mpr hi) _)

lemma H_disc (u : ℤ × ℤ) :
    ∃ n : ℕ, (denom s : ℝ)^s.m * f.H u = n := by
  obtain ⟨i,hi⟩ := exists_max s e (coords s (f.over ℝ) (liftVec ℝ u))
  refine ⟨denom s^(s.m-s.p i) * (e.A i).natAbs * (hom (s.n i) (f.G i) u).natAbs^s.p i,
    ?_⟩
  rw [H, ← hi, term, e.abs_real]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [show ((hom (s.n i) (f.G i) u).natAbs : ℝ) =
    |((hom (s.n i) (f.G i) u : ℤ) : ℝ)| by simp]
  rw [f.output, abs_mul, Nat.abs_cast, mul_pow]
  calc
    _ = (denom s : ℝ)^(s.m-s.p i+s.p i) * ((e.A i).natAbs *
        |coords s (f.over ℝ) (liftVec ℝ u) i|^s.p i) := by
      rw [Nat.sub_add_cancel (s.p_le_m i)]
    _ = _ := by rw [pow_add]; ring

lemma H_ge {u : ℤ × ℤ} (hu : u ≠ 0) :
    1 ≤ (denom s : ℝ)^s.m * f.H u := by
  obtain ⟨n,hn⟩ := f.H_disc u
  have hp := mul_pos (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr (denom_pos s)) s.m)
    (f.H_pos hu)
  rw [hn] at hp ⊢
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hp)

end Chart

end SphericalPoints
