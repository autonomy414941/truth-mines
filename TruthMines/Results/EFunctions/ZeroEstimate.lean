module

public import TruthMines.Results.EFunctions.Degree

/-!
# A zero estimate without regular-singular hypotheses

The weighted test determinants force full cyclic rank. The remaining
degree bounds the order of the Wronskian at one. No assumption on the
local singularities of the differential system is needed at either point.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset

variable {I L : Type} [DecidableEq I]

def unitFrame (i : I) : I → Poly := Pi.single i 1

variable [Fintype I]

lemma combine_unit (x : I → Poly) : combine unitFrame x = x := by
  ext i : 1
  simp [combine_apply, unitFrame, Pi.single_apply]

lemma mix_unit (b : I → I → Poly) : mix (Matrix.of b) unitFrame = b :=
  funext fun i => combine_unit (b i)

lemma testDet_basis (f : L → Test I) (u : I → L) {b : I → I → Poly}
    (hb : LinearIndependent Poly b) (hu : testDet f unitFrame u ≠ 0) : testDet f b u ≠ 0 := by
  have hd : (Matrix.of b).det ≠ 0 := det_ne_zero_of_independent hb
  rw [← mix_unit b, testDet_mix]
  exact mul_ne_zero (mt Polynomial.coe_eq_zero_iff.mp hd) hu

variable {d : ℕ} {g : Poly} {A : Matrix (Fin d) (Fin d) Poly}
    {f : L → Test (Fin d)} {w : L → ℕ} {u : Fin d → L} {R N K : ℕ}

def High (D : Connection g (Fin d → Poly)) (f : L → Test (Fin d)) (w : L → ℕ)
    (R N : ℕ) : Prop :=
  ∀ (r : ℕ) (b : Fin r → Fin d → Poly) (C : Matrix (Fin r) (Fin r) Poly),
    0 < r → r < d → LinearIndependent Poly b → Stable D b C →
      ∃ v : Fin r → L, testDet f b v ≠ 0 ∧ r*N < R*(∑ j, w (v j))

def wronskian (D : Connection g (Fin d → Poly)) (p : Fin d → Poly) :=
  Matrix.of (D.consecutive p d)

private lemma compare {s t a b c e : ℕ} (ht : e < t)
    (he : a*t+s ≤ b*t+e) (ha : b < a+c) : s < c*t := by
  have h : b*t+t ≤ a*t+c*t := by
    rw [← add_mul, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ha
  omega

theorem zero_estimate [Fintype L] (hg : g ≠ 0)
    (h : Compatible (Connection.coordinates g A) f w)
    (hu : testDet f unitFrame u ≠ 0)
    (hh : High (Connection.coordinates g A) f w R N)
    (hk : d*N < R*(∑ j, w (u j)) + K) (H : ℕ) :
    ∃ Z : ℕ, ∀ {t : ℕ} {p : Fin d → Poly}, Z < t → p ≠ 0 →
      DegreeBound p (N*t) → Vanishes f w (R*t) H p →
      let W := wronskian (Connection.coordinates g A) p
      W.det ≠ 0 ∧ W.det.rootMultiplicity 1 < K*t := by
  obtain ⟨Z,hZ⟩ := h.two_point hg H
  refine ⟨Z, fun {t p} ht hp hn hz => ?_⟩
  let D := Connection.coordinates g A
  obtain ⟨r,b,C,E,hr,hrd,hb,hC,hE,he⟩ := D.cyclic_frame hp
  rw [Fintype.card_fin] at hrd
  have ham (v : Fin r → L) (hv : testDet f b v ≠ 0) (m : Fin r → Fin d) (hm : minors b m ≠ 0)
      (k : ℕ) (hk : r*N < R*(∑ j, w (v j)) + k) :
      minors (mix E b) m ≠ 0 ∧ (minors (mix E b) m).rootMultiplicity 1 < k*t := by
    have hu' : testDet f (mix E b) v ≠ 0 := by
      rw [testDet_mix]
      exact mul_ne_zero (mt Polynomial.coe_eq_zero_iff.mp hE) hv
    have hm' : minors (mix E b) m ≠ 0 := by rw [minors_mix]; exact mul_ne_zero hE hm
    have hl := hZ hn hz b C E (by simpa) hC he v m hu' hm'
    rw [mul_right_comm R t, ← mul_assoc r] at hl
    exact ⟨hm', compare ht hl hk⟩
  rcases hrd.eq_or_lt with rfl | hr'
  · have hm : minors b id ≠ 0 := det_ne_zero_of_independent hb
    have ha := ham u (testDet_basis f u hb hu) id hm K hk
    rw [← he] at ha
    exact ha
  · obtain ⟨v,hv,hv'⟩ := hh _ b C hr hr' hb hC
    obtain ⟨m,hm⟩ := exists_minor hb
    have hfalse := (ham v hv m hm 0 hv').2
    simp at hfalse

end TruthMines.EFunctions
