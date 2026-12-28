-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ConductorBoxCoefficients4

/-! # Exact change of conductor cutoff and translation of valuation boxes -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)

/-- Clip an actual finite valuation tuple to a smaller coordinate box. -/
def conductorBoxClip4 (e : ι → ℕ) (t : ConductorBox4 d) : ConductorBox4 e :=
  fun i => ⟨min (t i).val (e i),Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem conductorWeightClip1_4 {R : Type*} [CommRing R] (r : R) {d e : ℕ}
    (he : e≤d) (s : Fin (e+1)) :
    ∑ t : Fin (d+1), (if min t.val e=s.val then conductorShellWeight4 r t else 0) =
      conductorShellWeight4 r s := by
  by_cases hs : s.val<e
  · let t₀ : Fin (d+1) := ⟨s.val,by omega⟩
    have h (t : Fin (d+1)) : min t.val e=s.val ↔ t=t₀ := by
      constructor
      · intro h
        apply Fin.ext
        dsimp [t₀]
        omega
      · rintro rfl
        simp [t₀,Nat.min_eq_left (Nat.le_of_lt hs)]
    simp_rw [h]
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ t₀)]
    have ht : t₀.val<d := by dsimp [t₀]; omega
    simp [conductorShellWeight4,t₀,hs,ht]
  · have hse : s.val=e := by omega
    let k : Fin (d+1) := ⟨e,by omega⟩
    have h (t : Fin (d+1)) : min t.val e=s.val ↔ k.val≤t.val := by
      dsimp [k]
      omega
    simp_rw [h]
    rw [conductorShellWeight4_tail]
    simp [conductorShellWeight4,k,hse]

private theorem conductorWeightClip4 {R : Type*} [CommRing R] (r : ι → R)
    (e : ι → ℕ) (he : ∀ i, e i≤d i) (s : ConductorBox4 e) :
    (∑ t : ConductorBox4 d, if conductorBoxClip4 d e t=s then
      ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) =
      ∏ i : ι, conductorShellWeight4 (r i) (s i) := by
  have h (t : ConductorBox4 d) :
      (if conductorBoxClip4 d e t=s then ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) =
        ∏ i : ι, (if min (t i).val (e i)=(s i).val then
          conductorShellWeight4 (r i) (t i) else 0) := by
    by_cases h : conductorBoxClip4 d e t=s
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      have hi := congrArg (fun x : ConductorBox4 e => (x i).val) h
      exact (ite_eq_left hi).symm
    · have hn : ∃ i, min (t i).val (e i) ≠ (s i).val :=
        not_forall.mp (fun hh => h (funext fun i => Fin.ext (hh i)))
      obtain ⟨i,hi⟩ := hn
      rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i t =>
    if min t.val (e i)=(s i).val then conductorShellWeight4 (r i) t else 0)]
  simp_rw [conductorWeightClip1_4 _ (he _)]

/-- Exact independence of an artificially deeper conductor cutoff for
a function already constant on clipped coordinates. -/
theorem conductorBoxReduceWeightedSum4 {R : Type*} [CommRing R] (r : ι → R)
    (e : ι → ℕ) (he : ∀ i, e i≤d i) (g : ConductorBox4 e → R) :
    (∑ t : ConductorBox4 d, g (conductorBoxClip4 d e t) *
      ∏ i : ι, conductorShellWeight4 (r i) (t i)) =
      ∑ s : ConductorBox4 e, g s * ∏ i : ι, conductorShellWeight4 (r i) (s i) := by
  calc
    _ = ∑ t : ConductorBox4 d, ∑ s : ConductorBox4 e, if conductorBoxClip4 d e t=s then
      g s * ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      simp
    _ = ∑ s : ConductorBox4 e, g s * (∑ t : ConductorBox4 d, if conductorBoxClip4 d e t=s then
      ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    _ = _ := by simp_rw [conductorWeightClip4 d r e he]

/-- Translate the truncated lower faces of a coordinate box by a
nonnegative valuation tuple. -/
def conductorBoxShiftEquiv4 (j : ι → ℕ) (hj : ∀ i,j i≤d i) :
    ConductorBox4 (fun i => d i-j i) ≃ {t : ConductorBox4 d // ∀ i,j i≤(t i).val} := by
  let f : ConductorBox4 (fun i => d i-j i) → {t : ConductorBox4 d // ∀ i,j i≤(t i).val} :=
    fun s => ⟨fun i => ⟨j i+(s i).val,by
      have hs : (s i).val<d i-j i+1 := (s i).isLt
      have hj' := hj i
      omega⟩,fun i => Nat.le_add_right _ _⟩
  let g : {t : ConductorBox4 d // ∀ i,j i≤(t i).val} → ConductorBox4 (fun i => d i-j i) :=
    fun t i => ⟨(t.val i).val-j i,by
      change (t.val i).val-j i < d i-j i+1
      have ht := t.property i
      have ht' : (t.val i).val<d i+1 := (t.val i).isLt
      omega⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun s => funext fun i => Fin.ext (show j i+(s i).val-j i=(s i).val by omega)
      right_inv := fun t => Subtype.ext (funext fun i => Fin.ext (show
          j i+((t.val i).val-j i)=(t.val i).val by have := t.property i; omega)) }

/-- Multiplicative weight of translation by actual valuation powers. -/
theorem conductorBoxShiftedWeightedSum4 {R : Type*} [CommRing R] (r : ι → R)
    (j : ι → ℕ) (hj : ∀ i,j i≤d i)
    (g : ConductorBox4 (fun i => d i-j i) → R) :
    (∑ t : ConductorBox4 d, if ht : ∀ i,j i≤(t i).val then
      g ((conductorBoxShiftEquiv4 d j hj).symm ⟨t,ht⟩) *
        ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) =
      (∏ i : ι, r i^j i) *
        ∑ s : ConductorBox4 (fun i => d i-j i), g s * ∏ i : ι, conductorShellWeight4 (r i) (s i) := by
  let f : ConductorBox4 d → R := fun t => if ht : ∀ i,j i≤(t i).val then
      g ((conductorBoxShiftEquiv4 d j hj).symm ⟨t,ht⟩) *
        ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0
  have hs := (Fintype.sum_subtype_add_sum_subtype (fun t : ConductorBox4 d => ∀ i,j i≤(t i).val) f).symm
  change (∑ t, f t)=_ at hs
  change (∑ t, f t)=_
  rw [hs]
  have hz : (∑ t : {x : ConductorBox4 d // ¬ ∀ i,j i≤(x i).val}, f t.val)=0 :=
    Finset.sum_eq_zero fun t _ => by simp [f,t.property]
  rw [hz,add_zero]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (conductorBoxShiftEquiv4 d j hj).symm
  intro t
  let s := (conductorBoxShiftEquiv4 d j hj).symm t
  have he : (∏ i : ι, conductorShellWeight4 (r i) (t.val i)) =
      (∏ i : ι, r i^j i)*∏ i : ι, conductorShellWeight4 (r i) (s i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h : (t.val i).val = j i+(s i).val := by
      change (t.val i).val = j i+((t.val i).val-j i)
      have := t.property i
      omega
    have hh : (t.val i).val < d i ↔ (s i).val < d i-j i := by
      rw [h]
      omega
    rw [h] at hh
    simp only [conductorShellWeight4,h,pow_add,hh]
    ring
  change (if ht : ∀ i,j i≤(t.val i).val then
      g ((conductorBoxShiftEquiv4 d j hj).symm ⟨t.val,ht⟩) *
        ∏ i : ι, conductorShellWeight4 (r i) (t.val i) else 0) = _
  rw [dite_eq_left t.property]
  change g s * _ = _
  rw [he]
  ring

end TruthMines.Results.GL4BeyondEndoscopy
