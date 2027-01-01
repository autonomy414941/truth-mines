/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicFactorTriangle

/-! # Complementary powers in a nilpotent scalar factorization

A single finite homology group suffices; the underlying module need not have finite length.
We use the exact scalar factor triangle to obtain the recurrence, rather than a Jordan form
or any freeness assumption. Stacks Project, Lemma 42.3.3 (scalar case). -/

@[expose] public noncomputable section
open CategoryTheory Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R] (M : ModuleCat.{v} R)

theorem scalarComplex_congr {a b a' b' : R} (h₁ : a = a') (h₂ : b = b')
    {hab : ∀ x : M, (a*b) • x = 0} {hab' : ∀ x : M, (a'*b') • x = 0} :
    scalarComplex a b M hab = scalarComplex a' b' M hab' := by subst a'; subst b'; rfl

/-- Odd homology with the two scalars exchanged is the same kernel modulo image as the
original even homology, with no finiteness assumptions. -/
def swapParity (a b : R) (h : ∀ x : M, (a*b) • x = 0) (h' : ∀ x : M, (b*a) • x = 0) :
    (scalarComplex a b M h).homology 0 ≅ (scalarComplex b a M h').homology 1 := by
  let K := scalarComplex a b M h
  let L := scalarComplex b a M h'
  have h10 : (ComplexShape.down (ZMod 2)).Rel 1 0 := by decide
  have h01 : (ComplexShape.down (ZMod 2)).Rel 0 1 := by decide
  let e := K.homologyIsoSc' 1 0 1 ((ComplexShape.down _).prev_eq' h10) ((ComplexShape.down _).next_eq' h01)
  let e' := L.homologyIsoSc' 0 1 0 ((ComplexShape.down _).prev_eq' h01) ((ComplexShape.down _).next_eq' h10)
  exact e ≪≫ (eqToIso (by rfl)) ≪≫ e'.symm

variable (z : R) (n : ℕ) (hz : ∀ x : M, z^n • x = 0)

def complementaryPowers (i : ℕ) (hi : i ≤ n) : ChainComplex (ModuleCat.{v} R) (ZMod 2) :=
  scalarComplex (z^i) (z^(n-i)) M (by simpa [← pow_add,Nat.add_sub_of_le hi] using hz)

include hz in
private theorem lineAnnihilator {i : ℕ} (hi : i+1 ≤ n) :
    ∀ x : M, (z^i*z*z^(n-(i+1))) • x = 0 := by
  simpa [← pow_succ,←pow_add,Nat.add_sub_of_le hi] using hz

private theorem product_eq_next {i : ℕ} (hi : i+1 ≤ n) :
    scalarComplex (z^i*z) (z^(n-(i+1))) M (lineAnnihilator M z n hz hi) =
      complementaryPowers M z n hz (i+1) hi :=
  scalarComplex_congr M (pow_succ z i).symm rfl

private theorem left_eq_prev {i : ℕ} (hi : i+1 ≤ n) :
    scalarComplex (z^i) (z*z^(n-(i+1))) M
      (leftAnnihilator _ _ _ M (lineAnnihilator M z n hz hi)) =
      complementaryPowers M z n hz i (by omega) := by
  apply scalarComplex_congr M rfl
  rw [←pow_succ',show n-(i+1)+1 = n-i by omega]

private theorem right_eq_one {i : ℕ} (hi : i+1 ≤ n) :
    scalarComplex z (z^i*z^(n-(i+1))) M
      (rightAnnihilator _ _ _ M (lineAnnihilator M z n hz hi)) =
      complementaryPowers M z n hz 1 (by omega) := by
  apply scalarComplex_congr M (pow_one z).symm
  rw [←pow_add,show i+(n-(i+1)) = n-1 by omega]

theorem complementary_swap (i : ℕ) (hi : i ≤ n) :
    Nonempty ((complementaryPowers M z n hz i hi).homology 0 ≅
      (complementaryPowers M z n hz (n-i) (Nat.sub_le _ _)).homology 1) := by
  unfold complementaryPowers
  have ee : n-(n-i) = i := by omega
  have hrev : ∀ x : M, (z^(n-i)*z^i) • x = 0 := by simpa [← pow_add,Nat.sub_add_cancel hi] using hz
  exact ⟨(swapParity M (z^i) (z^(n-i)) _ hrev) ≪≫
    (HomologicalComplex.homologyFunctor _ _ (1 : ZMod 2)).mapIso
      (eqToIso (scalarComplex_congr M rfl (congrArg (fun j ↦ z^j) ee.symm)))⟩

/-- Endpoint at i=0: the incoming map in even degree, and the outgoing map in odd
degree, are both the identity. -/
theorem complementary_zero_acyclic :
    (complementaryPowers M z n hz 0 (Nat.zero_le _)).Acyclic := by
  intro i
  rcases twoCases i with rfl|rfl
  · rw [HomologicalComplex.exactAt_iff' _ 1 0 1
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1)),
      ShortComplex.moduleCat_exact_iff]
    intro x _; exact ⟨x,by change z^0 • x = x; rw [pow_zero,one_smul]⟩
  · rw [HomologicalComplex.exactAt_iff' _ 0 1 0
      ((ComplexShape.down (ZMod 2)).prev_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 0 1))
      ((ComplexShape.down (ZMod 2)).next_eq' (by decide : (ComplexShape.down (ZMod 2)).Rel 1 0)),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    change z^0 • x = 0 at hx
    rw [pow_zero,one_smul] at hx
    exact ⟨0,by change z^(n-0) • 0 = x; rw [smul_zero,hx]⟩

variable (hn : 0 < n)
variable (h1 : IsFiniteLength R ((complementaryPowers M z n hz 1 hn).homology 1))
include hn h1

theorem complementary_finite_odd (i : ℕ) (hi : i ≤ n) :
    IsFiniteLength R ((complementaryPowers M z n hz i hi).homology 1) := by
  induction i with
  | zero =>
    have := ModuleCat.isZero_iff_subsingleton.mp ((complementary_zero_acyclic M z n hz 1).isZero_homology)
    exact length_ne_top_iff.mp (by simp)
  | succ i ih =>
    rw [← product_eq_next M z n hz hi]
    apply factor_finite
    · rw [left_eq_prev M z n hz hi]; exact ih (by omega)
    · rw [right_eq_one M z n hz hi]; exact h1

theorem complementary_finite (i : ℕ) (hi : i ≤ n) (j : ZMod 2) :
    IsFiniteLength R ((complementaryPowers M z n hz i hi).homology j) := by
  rcases twoCases j with rfl|rfl
  · obtain ⟨e⟩ := complementary_swap M z n hz i hi
    exact (complementary_finite_odd M z n hz hn h1 _ (Nat.sub_le _ _)).of_injective e.toLinearEquiv.injective
  · exact complementary_finite_odd M z n hz hn h1 i hi

private theorem complementary_recurrence {i : ℕ} (hi : i+1 ≤ n) :
    euler (complementaryPowers M z n hz (i+1) hi) =
      euler (complementaryPowers M z n hz i (by omega)) + euler (complementaryPowers M z n hz 1 hn) := by
  rw [←product_eq_next M z n hz hi,←left_eq_prev M z n hz hi,←right_eq_one M z n hz hi]
  apply factor_euler
  · rw [left_eq_prev M z n hz hi]; exact complementary_finite M z n hz hn h1 _ _
  · rw [right_eq_one M z n hz hi]; exact complementary_finite M z n hz hn h1 _ _

private theorem complementary_euler_mul (i : ℕ) (hi : i ≤ n) :
    euler (complementaryPowers M z n hz i hi) =
      (i:ℤ) * euler (complementaryPowers M z n hz 1 hn) := by
  induction i with
  | zero =>
    let K := complementaryPowers M z n hz 0 hi
    have sub (j : ZMod 2) : Subsingleton (K.homology j) :=
      ModuleCat.isZero_iff_subsingleton.mp ((complementary_zero_acyclic M z n hz j).isZero_homology)
    let := sub 0; let := sub 1
    change (↑(length R (K.homology 0)).toNat : ℤ) - ↑(length R (K.homology 1)).toNat = _
    simp
  | succ i ih =>
    rw [complementary_recurrence M z n hz hn h1 hi, ih (by omega),Nat.cast_succ, add_mul,one_mul]

/-- For a nilpotent scalar, the Herbrand index for every pair of complementary powers is
zero. Only the group ker(z)/image(z^(n−1)) is assumed to have finite length. -/
theorem complementary_euler_zero (i : ℕ) (hi : i ≤ n) :
    euler (complementaryPowers M z n hz i hi) = 0 := by
  let K := complementaryPowers M z n hz n le_rfl
  let L := complementaryPowers M z n hz 0 (Nat.zero_le _)
  have subL (j : ZMod 2) : Subsingleton (L.homology j) :=
    ModuleCat.isZero_iff_subsingleton.mp ((complementary_zero_acyclic M z n hz j).isZero_homology)
  obtain ⟨e⟩ := complementary_swap M z n hz n le_rfl
  obtain ⟨f⟩ := complementary_swap M z n hz 0 (Nat.zero_le _)
  have subA : Subsingleton (K.homology 0) := by
    have eqn : complementaryPowers M z n hz (n-n) (Nat.sub_le _ _) = L := by
      apply scalarComplex_congr M <;> simp
    let e' : K.homology 0 ≅ L.homology 1 := e ≪≫ (HomologicalComplex.homologyFunctor _ _ (1 : ZMod 2)).mapIso (eqToIso eqn)
    exact ⟨fun x y ↦ e'.toLinearEquiv.injective ((subL 1).allEq _ _)⟩
  have subB : Subsingleton (K.homology 1) := by
    have eqn : complementaryPowers M z n hz (n-0) (Nat.sub_le _ _) = K := by
      apply scalarComplex_congr M <;> simp
    let f' : L.homology 0 ≅ K.homology 1 := f ≪≫ (HomologicalComplex.homologyFunctor _ _ (1 : ZMod 2)).mapIso (eqToIso eqn)
    exact ⟨fun x y ↦ f'.symm.toLinearEquiv.injective ((subL 0).allEq _ _)⟩
  have en : euler K = 0 := by
    unfold euler
    simp
  have ee := complementary_euler_mul M z n hz hn h1 n le_rfl
  change euler K = _ at ee
  rw [en,eq_comm,mul_eq_zero] at ee
  have hne : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [complementary_euler_mul M z n hz hn h1 i hi,ee.resolve_left hne,mul_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
