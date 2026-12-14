module

public import TruthMines.DyadicFractions.Diagonal

/-!
# Separation once the diagonal set has stopped growing

On the changed sites the remaining diagonal weight is now exactly
one minus twice the square of the change. Interpolation distinguishes
all changes, even when their original shear weights coincide.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable [CharZero K] {v : Bits J → K} {t : J → K} {B : J → Prop}

theorem Trigger.separate (h : Trigger t (switched t *ᵥ v)) (hv : Balanced B v)
    (ht : Regular t) (ha : ∀ j, active t j → B j) (x : Fin 2) (f : K → K) (hf : f 0 = 0) :
    pack (fun j => raise x (f (t j))) *ᵥ switched t *ᵥ v = switched t *ᵥ v := by
  obtain ⟨g,hg,hs⟩ := h x
  let d := residue t B
  have hex (y : K) : ∃ c : K, ∀ j, active t j → d j = y → c * g (t j) = f (t j) := by
    by_cases hn : ∃ i, active t i ∧ d i = y
    · obtain ⟨i,hi,rfl⟩ := hn
      refine ⟨f (t i) / g (t i),fun j hj he => ?_⟩
      simp only [d,residue,marked,ite_eq_left (ha _ hi),ite_eq_left (ha _ hj),mul_one] at he
      have he' : t j ^ 2 = t i ^ 2 := mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
        (sub_right_inj.mp he)
      rw [ht.separate _ _ he',div_mul_cancel₀ _ (mt (hg i).mp hi)]
    · exact ⟨0,fun j hj he => (hn ⟨j,hj,he⟩).elim⟩
  choose F hF using hex
  apply Shear.fixed
  refine Kills.cong (hs.functional (h.project hv) F) fun j => ?_
  by_cases hj : t j = 0
  · have hh := (hg j).mpr hj
    rw [hj] at hh
    simp [hj,hf,hh]
  · exact congrArg (rootMat x) (hF _ j hj rfl)

omit [CharZero K] in
theorem shock_factors (t : K) : shock t = raise 0 (-1) * raise 1 (-t) * raise 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raise,shock,lower,upper,Matrix.mul_apply,Fin.sum_univ_two]; ring

theorem Trigger.undo (h : Trigger t (switched t *ᵥ v)) (hv : Balanced B v)
    (ht : Regular t) (ha : ∀ j, active t j → B j) : switched t *ᵥ v = v := by
  let w := switched t *ᵥ v
  let f : K → K := fun a => if a = 0 then 0 else 1
  have he (a : K) : shock (-a) = raise 0 (-f a) * raise 1 a * raise 0 (f a) := by
    by_cases hn : a = 0
    · simp [hn,f,shock_zero,raise_zero]
    · rw [shock_factors,neg_neg]
      simp [f,hn]
  have hw : switched (-t) *ᵥ w = w := by
    simp only [switched,Pi.neg_apply,he,pack_mul,← mulVec_mulVec]
    rw [h.separate hv ht ha 0 f (by simp [f]),h.separate hv ht ha 1 (fun a => a) rfl,
      h.separate hv ht ha 0 (fun a => -f a) (by simp [f])]
  change switched (-t) *ᵥ switched t *ᵥ v = _ at hw
  simp only [mulVec_mulVec,switched,← pack_mul,Pi.neg_apply,shock_cancel,pack_one,
    one_mulVec] at hw
  exact hw.symm

def Stable (A : J → Prop) (v : Bits J → K) :=
  ∀ (x : Fin 2) (s : K), act A (raise x s) *ᵥ v = v

theorem Trigger.stable (h : Trigger t (switched t *ᵥ v)) (hv : Balanced B v)
    (ht : Regular t) (ha : ∀ j, active t j → B j) {c : K} (hc : c ≠ 0) :
    Stable (fun j => t j = c) v := by
  intro x s
  have he := h.separate hv ht ha x (fun y => if y = c then s else 0) (ite_eq_right (Ne.symm hc))
  rw [h.undo hv ht ha] at he
  simpa only [act,apply_ite (raise x),raise_zero] using he


end TruthMines.DyadicFractions
