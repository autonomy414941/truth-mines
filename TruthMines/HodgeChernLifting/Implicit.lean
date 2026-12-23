module

public import TruthMines.HodgeChernLifting.Adic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Abel

/-!
# Implicit equations with scalar compatibility identities

The derivative need only hit the vectors allowed by the linearized
identities. The central criterion suffices even for infinitely many
scalar identities, without freeness or flatness assumptions. We use
one unit pivot at a time in a finite expression for the current error.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A X Y : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

private def combine (I : Ideal A) (l : List (I × Y)) : Y :=
  (l.map fun p => (p.1 : A) • p.2).sum

omit [IsLocalRing A] in
private theorem combine_of_mem {I : Ideal A} {z : Y} (hz : z ∈ thick Y I) :
    ∃ l : List (I × Y), combine I l = z := by
  refine Submodule.smul_induction_on hz (fun a ha y _ => ?_) (fun v w hv hw => ?_)
  · exact ⟨[(⟨a,ha⟩,y)], by simp [combine]⟩
  · obtain ⟨l, rfl⟩ := hv
    obtain ⟨k, rfl⟩ := hw
    exact ⟨l ++ k, by simp [combine]⟩

variable (D : X →ₗ[A] Y) (S : Set (Y →ₗ[A] A))

/-- Every centrally compatible error can be absorbed by a first-order change. -/
def CentralExact : Prop := ∀ y : Y, (∀ s ∈ S, s y ∈ maximalIdeal A) →
  ∃ x : X, y - D x ∈ thick Y (maximalIdeal A)

theorem CentralExact.lift (h : CentralExact D S) {I : Ideal A} {z : Y}
    (hz : z ∈ thick Y I) (hs : ∀ s ∈ S, s z ∈ I * maximalIdeal A) :
    ∃ x ∈ thick X I, z - D x ∈ thick Y (I * maximalIdeal A) := by
  obtain ⟨l, rfl⟩ := combine_of_mem hz
  suffices ∀ P : Y →ₗ[A] Y, (∀ s ∈ S, s (P (combine I l)) ∈ I * maximalIdeal A) →
      ∃ x ∈ thick X I, P (combine I l) - D x ∈ thick Y (I * maximalIdeal A) from
    this LinearMap.id hs
  clear hs hz
  induction l with
  | nil => exact fun P _ => ⟨0, Submodule.zero_mem _, by simp [combine]⟩
  | cons p l ih =>
    rintro P hp
    let a : A := p.1
    let v := P p.2
    have he : P (combine I (p :: l)) = a • v + P (combine I l) := by
      simp [combine, a, v]
    simp only [he] at hp ⊢
    by_cases hv : ∀ s ∈ S, s v ∈ maximalIdeal A
    · obtain ⟨u,hu⟩ := h v hv
      obtain ⟨x,hx,hx'⟩ := ih P (fun s hS => by
        have hp' := hp s hS
        rw [map_add, map_smul] at hp'
        exact (Submodule.add_mem_iff_right _ (Ideal.mul_mem_mul p.1.property (hv s hS))).mp hp')
      refine ⟨a • u + x, Submodule.add_mem _
        (Submodule.smul_mem_smul p.1.property Submodule.mem_top) hx, ?_⟩
      rw [map_add, map_smul, add_sub_add_comm, ← smul_sub]
      apply Submodule.add_mem _ _ hx'
      rw [thick, Submodule.mul_smul]
      exact Submodule.smul_mem_smul p.1.property hu
    · push Not at hv
      obtain ⟨s,hs,hu⟩ := hv
      obtain ⟨r,hr⟩ := (notMem_maximalIdeal.mp hu).exists_left_inv
      let u := r • v
      let Q := (LinearMap.id : Y →ₗ[A] Y) - s.smulRight u
      have hq (z : Y) : Q z = z - s z • u := rfl
      have hv' : Q v = 0 := by rw [hq, show u = r • v from rfl, smul_smul, mul_comm, hr,
        one_smul, sub_self]
      let w := a • v + P (combine I l)
      have e : (Q.comp P) (combine I l) = w - s w • u := by
        rw [← hq]
        simp [w, hv']
      have ht : s w • u ∈ thick Y (I * maximalIdeal A) :=
        Submodule.smul_mem_smul (hp s hs) Submodule.mem_top
      obtain ⟨x,hx,hx'⟩ := ih (Q.comp P) (fun t ht' => by
        rw [e, map_sub]
        exact Submodule.sub_mem _ (hp t ht') (thick_coeff t ht))
      rw [e] at hx'
      refine ⟨x,hx,?_⟩
      change w - D x ∈ _
      rw [show w - D x = w - s w • u - D x + s w • u by abel]
      exact Submodule.add_mem _ hx' ht

variable [IsPrecomplete (maximalIdeal A) X] [IsHausdorff (maximalIdeal A) Y]

/-- Formal implicit function theorem for equations satisfying identities.
The linearization and compatibility estimates need only hold at
positive order. -/
theorem implicit_of_steps (F : X → Y)
    (h₀ : F 0 ∈ thick Y (maximalIdeal A))
    (hd : ∀ n : ℕ, ∀ x ∈ thick X (maximalIdeal A), ∀ u ∈ thick X (maximalIdeal A ^ (n+1)),
      F (x-u) - (F x - D u) ∈ thick Y (maximalIdeal A ^ (n+2)))
    (hs : ∀ n : ℕ, ∀ x ∈ thick X (maximalIdeal A), F x ∈ thick Y (maximalIdeal A ^ (n+1)) →
      ∃ u ∈ thick X (maximalIdeal A ^ (n+1)), F x - D u ∈ thick Y (maximalIdeal A ^ (n+2))) :
    ∃ x ∈ thick X (maximalIdeal A), F x = 0 := by
  let m := maximalIdeal A
  let P (n : ℕ) (x : X) := x ∈ thick X m ∧ F x ∈ thick Y (m^(n+1))
  have step (n : ℕ) (x : {x : X // P n x}) :
      ∃ y : {y : X // P (n+1) y}, x.val - y.val ∈ thick X (m^(n+1)) := by
    obtain ⟨u,hu,hu'⟩ := hs n x x.property.1 x.property.2
    have h₁ := (thick X m).sub_mem x.property.1
      (thick_mono (Ideal.pow_le_self (Nat.succ_ne_zero n)) hu)
    have h₂ := Submodule.add_mem _ (hd n x x.property.1 u hu) hu'
    rw [sub_add_cancel] at h₂
    exact ⟨⟨x.val-u,h₁,h₂⟩,by simpa using hu⟩
  choose nextTerm hnext using step
  let f (n : ℕ) : {x : X // P n x} :=
    Nat.rec (motive := fun n => {x : X // P n x})
      ⟨0, Submodule.zero_mem _, by simpa [m] using h₀⟩ nextTerm n
  let g (n : ℕ) := (f n).val
  have hstep (n : ℕ) : g n - g (n+1) ∈ thick X (m^(n+1)) := hnext n (f n)
  have cauchy {a b : ℕ} (hab : a ≤ b) : g a ≡ g b [SMOD thick X (m^a)] := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hb ih =>
      exact ih.trans (SModEq.sub_mem.mpr (thick_mono
        (Ideal.pow_le_pow_right (Nat.le_succ_of_le hb)) (hstep b)))
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := m) g cauchy
  have hv (n : ℕ) : g n - x ∈ thick X (m^n) := SModEq.sub_mem.mp (hx n)
  have hxm : x ∈ thick X m := by
    have hm := hv 1
    rw [pow_one] at hm
    simpa only [g, sub_sub_cancel] using (thick X m).sub_mem (f 1).property.1 hm
  refine ⟨x,hxm,(IsHausdorff.eq_iff_smodEq (I := m)).mpr (fun n => ?_)⟩
  apply SModEq.sub_mem.mpr
  rw [sub_zero]
  have e := hd n (g (n+1)) (f (n+1)).property.1 _ (hv (n+1))
  rw [sub_sub_cancel] at e
  have hy := Submodule.sub_mem (thick Y (m^(n+1)))
    (thick_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) (f (n+1)).property.2)
    (thick_map D (hv (n+1)))
  have hh := Submodule.add_mem _ (thick_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) e) hy
  rw [sub_add_cancel] at hh
  exact thick_mono (Ideal.pow_le_pow_right (Nat.le_succ n)) hh

end TruthMines.HodgeChernLifting
