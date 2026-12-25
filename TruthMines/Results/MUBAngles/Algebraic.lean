module

public import TruthMines.Results.MUBAngles.Vanishing
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

variable {X : Type*} [Fintype X]

/-- Discard transcendental coordinates before applying Galois automorphisms. -/
theorem no_complex_phase_frame [Nonempty X] [DecidableEq X] {d N m : ℕ} [NeZero N]
    {q : ℂ} {b : X → X → ℂ} (h : PhaseFrame d q b) (f : Factors N m Complex.I b)
    (hN : 24 ∣ N) (hd : d % 4 = 2) (hs : OutsideSmallClasses d)
    (hc : Fintype.card X = d^2) : False := by
  let K := algebraicClosure ℚ ℂ
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have hq : q ∈ K := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [h.scale]
    exact isIntegral_natCast _
  have hi : Complex.I ∈ K := by
    apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [Complex.I_sq]
    exact isIntegral_one.neg
  have hw (i j) : f.root i j ∈ K := by
    apply mem_algebraicClosure_iff'.mpr
    rcases f.torsion i j with ht|ht
    · rw [ht]; exact isIntegral_zero
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [ht]
    exact isIntegral_one
  have hb (i j) : b i j ∈ K := by
    rw [← mul_div_cancel_left₀ (b i j) f.scale_ne, f.factor]
    exact K.div_mem (K.mul_mem (hw i j) (K.add_mem (K.intCast_mem _)
      (K.mul_mem (K.intCast_mem _) hi))) (K.natCast_mem _)
  let y : K := ⟨q,hq⟩
  let I : K := ⟨Complex.I,hi⟩
  let z : X → X → K := fun i j => ⟨b i j, hb i j⟩
  let w : X → X → K := fun i j => ⟨f.root i j, hw i j⟩
  let e := K.val.toRingHom
  have h' : PhaseFrame d y z := PhaseFrame.reflect e h
  have hf : Nonempty (Factors N m I z) := by
    refine ⟨⟨w, f.a, f.c, ?_, f.odd, ?_, f.pythagoras, ?_⟩⟩
    · apply e.injective
      rw [map_pow, map_neg, map_one]
      exact Complex.I_sq
    · intro i j
      rcases f.torsion i j with ht|ht
      · exact .inl (e.injective (by rw [map_zero]; exact ht))
      exact .inr (e.injective (by rw [map_pow, map_one]; exact ht))
    · intro i j
      apply e.injective
      simp only [map_mul, map_natCast, map_add, map_intCast]
      exact f.factor i j
  exact no_phase_frame h' hf.some e hN hd hs hc

end TruthMines.Results.MUBAngles
