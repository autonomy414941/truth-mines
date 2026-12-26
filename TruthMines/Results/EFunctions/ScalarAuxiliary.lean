module

public import TruthMines.Results.EFunctions.LiftedRows

/-!
# One analytic test on an independent family

The nonzero analytic test has weight one. Its restriction to every
nonzero polynomial frame can be completed by coordinate tests, so the
same lower bound for the weight holds on every such frame.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset Filter PowerSeries

variable {d r : ℕ} {F : Fin d → Series} {g : Poly} {A : Matrix (Fin d) (Fin d) Poly}

def singleTest (F : Fin d → Series) := augment (fun _ : Unit => testRow F)

def singleWeight (d : ℕ) := augmentedWeights (Fin d) (fun _ : Unit => 1)

lemma singleTest_frame (hi : LinearIndependent Poly F) (hr : 0 < r)
    {b : Fin r → Fin d → Poly} (hb : LinearIndependent Poly b) :
    ∃ v : Fin r → Unit ⊕ Fin d, testDet (singleTest F) b v ≠ 0 ∧
      ∑ i, singleWeight d (v i) = 1 := by
  obtain ⟨t,ht⟩ := exists_minor hb
  let M := testMat coord b t
  let y (i : Fin r) := testRow F (b i)
  have hn : M.det ≠ 0 := by
    change testDet coord b t ≠ 0
    rwa [testDet_coord,ne_eq,Polynomial.coe_eq_zero_iff]
  have hy (i : Fin r) : y i ≠ 0 := by
    intro hz
    exact hb.ne_zero i (funext (Fintype.linearIndependent_iff.mp hi (b i) hz))
  have he : ∃ j, M.cramer y j ≠ 0 := by
    by_contra! h
    let i : Fin r := ⟨0,hr⟩
    have hh := congrFun (mulVec_cramer M y) i
    rw [show M.cramer y = 0 from funext h,mulVec_zero,Pi.zero_apply,
      Pi.smul_apply,smul_eq_mul] at hh
    exact mul_ne_zero hn (hy i) hh.symm
  obtain ⟨j,hj⟩ := he
  let v (k : Fin r) : Unit ⊕ Fin d := if k = j then .inl () else .inr (t k)
  have hm : testMat (singleTest F) b v = M.updateCol j y := by
    ext i k : 1
    by_cases h : k = j <;> simp only [testMat,of_apply,updateCol_apply,v,h,↓reduceIte] <;> rfl
  refine ⟨v,by rw [testDet,hm,← cramer_apply]; exact hj,?_⟩
  rw [sum_eq_single j]
  · simp [v,singleWeight,augmentedWeights]
  · intro k _ h; simp [v,h,singleWeight,augmentedWeights]
  · simp

lemma testRow_arithmetic {I : Type} [Fintype I] {F : I → Series} (hf : ∀ i, Arithmetic (F i))
    (p : I → Poly) : Arithmetic (testRow F p) := by
  rw [testRow_eq_sum]
  exact arithmetic_sum fun i _ => (hf i).smul _

theorem scalar_auxiliary (hg : g ≠ 0) (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    (hi : LinearIndependent Poly F) (hd : 0 < d) {N R : ℕ}
    (hN : 2 ≤ N) (hR : R + 1 = d*N) :
    ∃ (L : ℝ) (U : ℕ), 1 ≤ L ∧ ∀ᶠ t : ℕ in atTop, ∃ p : Fin d → Poly,
      DegreeBound p (N*t) ∧ Integral p 1 ∧ Small p (L^t) ∧
      X^(R*t-U) ∣ testRow F p ∧
      let W := wronskian (Connection.coordinates g Aᵀ) p
      W.det ≠ 0 ∧ W.det.rootMultiplicity 1 < 2*t := by
  have hunit : LinearIndependent Poly (unitFrame (I := Fin d)) := by
    refine Fintype.linearIndependent_iff.mpr fun x h i => ?_
    have he := combine_unit x
    rw [← he,combine_apply,h]
    rfl
  obtain ⟨u,hu,hw⟩ := singleTest_frame hi hd hunit
  have ho : Optimal (singleTest F) (singleWeight d) u := by
    refine ⟨hu,fun v hv => (weight_le _ hv).trans ?_⟩
    simp [singleWeight,augmentedWeights,Fintype.sum_sum_type] at hw ⊢
    exact hw.ge
  have ha : ∀ l p, Arithmetic (singleTest F l p) := by
    rintro (l|i) p
    · exact testRow_arithmetic hf p
    · exact arithmetic_poly _
  have hh : High (Connection.coordinates g Aᵀ) (singleTest F) (singleWeight d) R N := by
    intro r b _ hr hr' hb _
    obtain ⟨v,hv,he⟩ := singleTest_frame hi hr hb
    refine ⟨v,hv,?_⟩
    rw [he,mul_one]
    have := Nat.mul_le_mul_right N hr'
    rw [Nat.succ_mul] at this
    omega
  let U := ord (testDet (singleTest F) unitFrame u)
  obtain ⟨Z,hZ⟩ := zero_estimate (w := singleWeight d) (f := singleTest F) hg (hs.compatible (fun _ => 1)).augment hu hh
    (K := 2) (by rw [hw,mul_one]; omega) U
  obtain ⟨L,hL,haux⟩ := auxiliary ho ha (R := R) (N := N) (by rw [hw,mul_one,Fintype.card_fin]; omega)
  refine ⟨L,U,hL,?_⟩
  filter_upwards [eventually_gt_atTop Z] with t ht
  obtain ⟨p,hp,hdeg,hint,hsm,hv⟩ := haux t (by omega)
  refine ⟨p,hdeg,hint,hsm,?_,hZ ht hp hdeg hv⟩
  simpa only [U,singleTest,augment,singleWeight,augmentedWeights,Sum.elim_inl,mul_one] using hv (.inl ())

end TruthMines.EFunctions
