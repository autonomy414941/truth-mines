module

public import TruthMines.Results.SphericalPoints.Height

/-!
# A shortest primitive vector
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

lemma Frame.ne (M : Frame) : M.u ≠ 0 := by
  intro h
  have E := M.oriented
  simp [h,det] at E

lemma Frame.ne' (M : Frame) : M.v ≠ 0 := by
  intro h
  have E := M.oriented
  simp [h,det] at E

lemma coords_act {K : Type*} [Field K] (s : Signature) (F : Slot → K[X])
    (u v z : K × K) :
    coords s (change s F u v) z = coords s F (act u v z) :=
  funext fun _ => hom_slice ..

namespace Chart

variable {s : Signature} {e : Equation} (f : Chart s e)

theorem minimum : ∃ u : ℤ × ℤ, u ≠ 0 ∧ ∀ v, v ≠ 0 → f.H u ≤ f.H v := by
  classical
  let P (n : ℕ) := ∃ u : ℤ × ℤ, u ≠ 0 ∧ (denom s : ℝ)^s.m * f.H u = n
  have h : ∃ n, P n := by
    obtain ⟨n,hn⟩ := f.H_disc (1,0)
    exact ⟨n,(1,0),Frame.base.ne,hn⟩
  obtain ⟨u,hu,he⟩ := Nat.find_spec h
  refine ⟨u,hu,fun v hv => ?_⟩
  obtain ⟨n,hn⟩ := f.H_disc v
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr (denom_pos s)) s.m)
  rw [he, hn]
  exact_mod_cast Nat.find_min' h (show P n from ⟨v,hv,hn⟩)

theorem primitive_min {u : ℤ × ℤ} (hu : u ≠ 0) (hm : ∀ v, v ≠ 0 → f.H u ≤ f.H v) :
    IsCoprime u.1 u.2 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  let d := u.1.gcd u.2
  have hd : d ≠ 0 := fun h =>
    hu (Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2)
  by_contra hb
  have hd' : 1 < d := by change d ≠ 1 at hb; omega
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right u.1 u.2
  have hv : (a,b) ≠ (0 : ℤ × ℤ) := by
    intro h
    apply hu
    rw [show u = ((d : ℤ)*a,(d : ℤ)*b) from Prod.ext ha hb]
    have h₁ : a = 0 := congrArg Prod.fst h
    have h₂ : b = 0 := congrArg Prod.snd h
    simp [h₁,h₂]
  have he : f.H u = (d : ℝ)^s.m * f.H (a,b) := by
    have eq : liftVec ℝ u =
        ((d : ℝ)*(liftVec ℝ (a,b)).1,(d : ℝ)*(liftVec ℝ (a,b)).2) := by
      simp only [liftVec]
      apply Prod.ext
      · simp only
        rw [ha, Int.cast_mul, Int.cast_natCast]
      · simp only
        rw [hb, Int.cast_mul, Int.cast_natCast]
    rw [H, eq, height_smul, Nat.abs_cast]
    rfl
  have ht := hm (a,b) hv
  rw [he] at ht
  exact (not_lt.mpr ht) (lt_mul_of_one_lt_left (f.H_pos hv)
    (one_lt_pow₀ (by exact_mod_cast hd') s.mpos.ne'))

theorem first : ∃ M : Frame, ∀ v, v ≠ 0 → f.H M.u ≤ f.H v := by
  obtain ⟨u,hu,hm⟩ := f.minimum
  obtain ⟨M,rfl⟩ := Frame.complete (f.primitive_min hu hm)
  exact ⟨M,hm⟩

lemma H_move (M : Frame) (u : ℤ × ℤ) :
    (f.move M).H u = f.H (act M.u M.v u) := by
  simp only [H, over_move, coords_act, liftVec_act]

end Chart

end SphericalPoints
