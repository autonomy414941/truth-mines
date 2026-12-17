module

public import TruthMines.SpinResonance.Sector
public import TruthMines.SpinResonance.Window

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : F →ₗ[ℝ] F}

variable [CompleteSpace F] {b : J → Bit H}

/-- No approximation within half a unit vector can leave every label
in a finite collection of distant labels unchanged. -/
def Distant (b : J → Bit H) (loc : J → ℤ) (x : F) (p : ℤ) (d : ℕ) : Prop :=
  ∃ s : Finset J, (∀ i ∈ s, (d : ℤ) ≤ 2 * |loc i - p|) ∧
    ∀ u, (∀ i ∈ s, (b i).P u = 0) → 1/2 < ‖x - u‖

omit [CompleteSpace F] in
theorem Sector.best {s : Finset J} {Q : Bit H} (h : Sector b s Q) {u : F}
    (hu : ∀ i ∈ s, (b i).P u = 0) (v : F) :
    ‖v - Q.P v‖ ≤ ‖v-u‖ := by
  have he : Q.P u = u := by
    have hc := h.cost u
    rw [Finset.sum_eq_zero (fun i hi => by rw [hu i hi]; simp)] at hc
    have hi : ‖u - Q.P u‖^2 = 0 := le_antisymm ((Q.distance u).le.trans hc) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))).symm
  have hh : ‖(v-u) - Q.P (v-u)‖ ≤ ‖v-u‖ := Q.complement.contract _
  rwa [map_sub, he, sub_sub_sub_cancel_right] at hh

variable {n : ℕ} {W : ℝ} {f : Fields n} {x l r : ℕ → F}

/-- This holds simultaneously for every choice and placement of bits.
Only detection of the first spin flip is needed. -/
theorem Resonance.distant (h : Resonance W f) (hW : 512 ≤ W)
    (S : Window H f x l r) (hH : SymmetricOp H) (hb : Compatible b)
    (hu : ‖x 0‖ = 1) (hv : ‖x (n+1)‖ = 1) (hd : Detected b (x 0))
    (loc : J → ℤ) (p : ℤ) :
    Distant b loc (x 0) p (n+1) ∨ Distant b loc (x (n+1)) (p+n+1) (n+1) := by
  classical
  by_contra! hno
  obtain ⟨s,hs⟩ := hd.approx
  let a := s.filter (fun i => (n:ℤ)+1 ≤ 2*|loc i-p|)
  let c := s.filter (fun i => ¬(n:ℤ)+1 ≤ 2*|loc i-p|)
  have ha : ∃ u, (∀ i ∈ a, (b i).P u = 0) ∧ ‖x 0 - u‖ ≤ 1/2 := by
    by_contra! hn
    exact hno.1 ⟨a, fun i hi => by simpa using (Finset.mem_filter.mp hi).2, hn⟩
  have hc : ∃ u, (∀ i ∈ c, (b i).P u = 0) ∧ ‖x (n+1) - u‖ ≤ 1/2 := by
    by_contra! hn
    refine hno.2 ⟨c, ?_, hn⟩
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    have h₁ := le_abs_self (loc i-p)
    have h₂ := neg_le_abs (loc i-(p+n+1))
    omega
  obtain ⟨R,hR⟩ := hb.sector a
  obtain ⟨Q,hQ⟩ := hb.sector c
  have hz : ‖R.P (Q.P (x 0))‖ < 1/4 := by
    apply hs (R.P.comp Q.P) (fun u => (R.contract _).trans (Q.contract u))
    intro i hi u
    by_cases h' : (n:ℤ)+1 ≤ 2*|loc i-p|
    · rw [LinearMap.comp_apply, ← hQ.commute, hR.kill i (Finset.mem_filter.mpr ⟨hi,h'⟩)]
    · rw [LinearMap.comp_apply, hQ.kill i (Finset.mem_filter.mpr ⟨hi,h'⟩), map_zero]
  obtain ⟨u,hu₁,hu₂⟩ := ha
  obtain ⟨v,hv₁,hv₂⟩ := hc
  have hclose : ‖Q.P (x 0) - R.P (Q.P (x 0))‖ ≤ 1/2 := by
    apply (hR.best (u := Q.P u) (fun i hi => by rw [hQ.commute, hu₁ i hi, map_zero]) _).trans
    rw [← map_sub]
    exact (Q.contract _).trans hu₂
  have hy := (hQ.best hv₁ _).trans hv₂
  have hxs := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  have hys := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [Bit.distance] at hxs hys
  apply h.no_separation hW S (Q.test hH)
  · rw [Bit.test_diag, hu]
    nlinarith [norm_nonneg (R.P (Q.P (x 0)))]
  · rw [Bit.test_diag, hv]
    rw [hv] at hys
    linarith

end TruthMines.SpinResonance
