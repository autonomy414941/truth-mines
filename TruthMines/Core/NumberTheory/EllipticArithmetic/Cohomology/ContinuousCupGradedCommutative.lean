/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupAssociative
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupDimensionShift

/-! Graded commutativity by genuine coinduced dimension shifting. This
is the dimension-shifting proof of NSW Proposition 1.4.4; no graded
commutativity of the cochain product itself is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [CompactSpace G]

omit [CompactSpace G] in
private theorem cup_shift_sign
    {X Y : ShortComplex (Rep.{0,0,0} k G)}
    (hX : X.ShortExact) (hXB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (hY : Y.ShortExact) (hYB : ∀ b : Y.X₂, IsLocallyConstant (fun g : G => Y.X₂.ρ g b))
    {B : Rep.{0,0,0} k G}
    (P₁ : X.X₁ →ₗ[k] B →ₗ[k] Y.X₁)
    (P₂ : X.X₂ →ₗ[k] B →ₗ[k] Y.X₂)
    (P₃ : X.X₃ →ₗ[k] B →ₗ[k] Y.X₃)
    (hP₁ : ∀ g a b, P₁ (X.X₁.ρ g a) (B.ρ g b) = Y.X₁.ρ g (P₁ a b))
    (hP₂ : ∀ g a b, P₂ (X.X₂.ρ g a) (B.ρ g b) = Y.X₂.ρ g (P₂ a b))
    (hP₃ : ∀ g a b, P₃ (X.X₃.ρ g a) (B.ρ g b) = Y.X₃.ρ g (P₃ a b))
    (hf : ∀ a b, Y.f.hom (P₁ a b) = P₂ (X.f.hom a) b)
    (hg : ∀ a b, Y.g.hom (P₂ a b) = P₃ (X.g.hom a) b)
    (p q : ℕ) (a : continuousCohomology (p+1) (discreteTopRep X.X₁))
    (b : continuousCohomology q (discreteTopRep B))
    (a' : continuousCohomology p (discreteTopRep X.X₃))
    (ha : nativeContinuousConnecting hX hXB p a' = a)
    (hih : nativeContinuousCupAt P₃ hP₃ p q (p+q) rfl a' b =
      (-1 : ℤ)^(p*q) • nativeContinuousCupAt P₃.flip (flippedCupPairing_equivariant P₃ hP₃)
        q p (p+q) (Nat.add_comm q p) b a') :
    nativeContinuousCupAt P₁ hP₁ (p+1) q (p+q+1) (by omega) a b =
      (-1 : ℤ)^((p+1)*q) • nativeContinuousCupAt P₁.flip (flippedCupPairing_equivariant P₁ hP₁)
        q (p+1) (p+q+1) (by omega) b a := by
  have hl := nativeContinuousCup_connecting_left hX hXB hY hYB P₁ P₂ P₃ hP₁ hP₂ hP₃
    hf hg p q (p+q) rfl a' b
  have hr := nativeContinuousCup_connecting_right hX hXB hY hYB P₁.flip P₂.flip P₃.flip
    (flippedCupPairing_equivariant P₁ hP₁) (flippedCupPairing_equivariant P₂ hP₂)
    (flippedCupPairing_equivariant P₃ hP₃)
    (fun b a => hf a b) (fun b a => hg a b) q p (p+q) (Nat.add_comm q p) b a'
  rw [ha] at hl hr
  rw [← hl,hih,map_zsmul,hr,smul_smul,← pow_add,Nat.succ_mul]

omit [CompactSpace G] in
private theorem gradedCup_transport
    {A A' B C C' : Rep.{0,0,0} k G} (hA : A = A') (hC : C = C')
    (P : A →ₗ[k] B →ₗ[k] C) (P' : A' →ₗ[k] B →ₗ[k] C') (hPP : HEq P P')
    (hP : ∀ g a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))
    (hP' : ∀ g a b, P' (A'.ρ g a) (B.ρ g b) = C'.ρ g (P' a b))
    (p q n : ℕ) (h : p+q=n)
    (a : continuousCohomology p (discreteTopRep A))
    (a' : continuousCohomology p (discreteTopRep A')) (haa : HEq a a')
    (b : continuousCohomology q (discreteTopRep B))
    (hlaw : nativeContinuousCupAt P hP p q n h a b =
      (-1 : ℤ)^(p*q) • nativeContinuousCupAt P.flip (flippedCupPairing_equivariant P hP)
        q p n (by omega) b a) :
    nativeContinuousCupAt P' hP' p q n h a' b =
      (-1 : ℤ)^(p*q) • nativeContinuousCupAt P'.flip (flippedCupPairing_equivariant P' hP')
        q p n (by omega) b a' := by
  subst A'
  subst C'
  have hp := eq_of_heq hPP
  subst P'
  have ha := eq_of_heq haa
  subst a'
  exact hlaw

set_option maxHeartbeats 200000 in
/-- NSW Proposition 1.4.4, graded commutativity for the actual continuous
cohomology of a profinite group, with any equivariant bilinear pairing
of discrete coefficients. In fact compactness and locally constant
coefficient orbits suffice. -/
theorem nativeContinuousCup_graded_comm (p q : ℕ) :
    ∀ (A B C : Rep.{0,0,0} k G)
      (P : A →ₗ[k] B →ₗ[k] C)
      (hP : ∀ (g : G) a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b)),
      (∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) →
      (∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b)) →
      (∀ c : C, IsLocallyConstant (fun g : G => C.ρ g c)) →
      ∀ (n : ℕ) (h : p+q=n)
        (a : continuousCohomology p (discreteTopRep A))
        (b : continuousCohomology q (discreteTopRep B)),
        nativeContinuousCupAt P hP p q n h a b =
          (-1 : ℤ)^(p*q) • nativeContinuousCupAt P.flip
            (flippedCupPairing_equivariant P hP) q p n (by omega) b a := by
  induction p with
  | zero =>
    intro A B C P hP hA hB hC n h a b
    have hn : n=q := by omega
    revert h
    subst n
    intro h
    simpa only [Nat.zero_mul,pow_zero,one_zsmul] using nativeContinuousCup_zero_comm P hP q a b
  | succ p ih =>
    intro A B C P hP hA hB hC n h a b
    have hn : n=p+q+1 := by omega
    revert h
    subst n
    intro h
    let X := nativeCoinducedShiftSequence A
    let Y := nativeCoinducedShiftSequence C
    let hX := nativeCoinducedShiftSequence_shortExact A
    let hY := nativeCoinducedShiftSequence_shortExact C
    let hXB := nativeCoinducedOrbit_locallyConstant A hA
    let hYB := nativeCoinducedOrbit_locallyConstant C hC
    let P₂ := coinducedCupPairing P
    let P₃ := coinducedQuotientCupPairing P
    let hP₂ := coinducedCupPairing_equivariant P hP
    let hP₃ := coinducedQuotientCupPairing_equivariant P hP
    obtain ⟨a',ha⟩ := nativeCoinducedShift_surjective A hA p a
    have hih := ih (nativeCoinducedQuotient A) B (nativeCoinducedQuotient C)
      P₃ hP₃ (nativeCoinducedQuotient_orbit A hA) hB
      (nativeCoinducedQuotient_orbit C hC) (p+q) rfl a' b
    have hs := cup_shift_sign (X := X) (Y := Y) (B := B) hX hXB hY hYB P P₂ P₃ hP hP₂ hP₃
      (coinducedCupPairing_constants P) (coinducedQuotientCupPairing_mk P)
      p q a b a' ha hih
    exact gradedCup_transport (A := X.X₁) (A' := A) (C := Y.X₁) (C' := C)
      rfl rfl P P HEq.rfl hP hP (p+1) q (p+q+1) h a a HEq.rfl b hs

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
