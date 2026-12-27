module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OrbitPullback

/-!
# Stationarity of the horizon jet through the second transverse shear
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


structure Shifted (κ t : ℝ) (w : Vec4) (J : DoubleNullJetData4) : Prop where
  lapse : J.Ω₀ (boost κ t w) = Real.exp ((κ/2)*t) * J.Ω₀ w
  g22 : J.g22 (boost κ t w) = Real.exp (0*t) * J.g22 w
  g23 : J.g23 (boost κ t w) = Real.exp (0*t) * J.g23 w
  g33 : J.g33 (boost κ t w) = Real.exp (0*t) * J.g33 w
  b12 : J.b12 (boost κ t w) = Real.exp (κ*t) * J.b12 w
  b13 : J.b13 (boost κ t w) = Real.exp (κ*t) * J.b13 w
  k22 : J.k22 (boost κ t w) = Real.exp (κ*t) * J.k22 w
  k23 : J.k23 (boost κ t w) = Real.exp (κ*t) * J.k23 w
  k33 : J.k33 (boost κ t w) = Real.exp (κ*t) * J.k33 w
  w1 : J.w1 (boost κ t w) = Real.exp (κ*t) * J.w1 w
  b22 : J.b22 (boost κ t w) = Real.exp ((2*κ)*t) * J.b22 w
  b23 : J.b23 (boost κ t w) = Real.exp ((2*κ)*t) * J.b23 w
  h22 : J.h22 (boost κ t w) = Real.exp ((2*κ)*t) * J.h22 w
  h23 : J.h23 (boost κ t w) = Real.exp ((2*κ)*t) * J.h23 w
  h33 : J.h33 (boost κ t w) = Real.exp ((2*κ)*t) * J.h33 w

private lemma shifted_cylinder (b t : ℝ) (w : Vec4) :
    Shifted (unitKerrKappa b) t w (cylUnitKerrVacJet b) := by
  have he (a : ℝ) : kerrExpWeight b a (boost (unitKerrKappa b) t w) =
      Real.exp (a * unitKerrKappa b * t) * kerrExpWeight b a w := by
    simp only [kerrExpWeight,boost_apply,mkVec4_one,← Real.exp_add]
    congr 1
    ring
  have hs : boost (unitKerrKappa b) t w 2 = w 2 := by simp [boost_apply]
  constructor <;> simp only [cylUnitKerrVacJet,he,hs,zero_mul,Real.exp_zero,one_mul,mul_assoc]
  all_goals congr 2; ring

lemma Shifted.congr {J K : DoubleNullJetData4} {κ t : ℝ} {w : Vec4} {S : Set Vec4}
    (h : Shifted κ t w J) (h₀ : w ∈ S) (h₁ : boost κ t w ∈ S)
    (he : JetDataEqOnStage5_4 S J K) : Shifted κ t w K := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := he _ h₀
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩ := he _ h₁
  exact ⟨b0.symm.trans ((h.lapse).trans (congrArg (_ * ·) a0)),
    b1.symm.trans ((h.g22).trans (congrArg (_ * ·) a1)),
    b2.symm.trans ((h.g23).trans (congrArg (_ * ·) a2)),
    b3.symm.trans ((h.g33).trans (congrArg (_ * ·) a3)),
    b4.symm.trans ((h.b12).trans (congrArg (_ * ·) a4)),
    b5.symm.trans ((h.b13).trans (congrArg (_ * ·) a5)),
    b6.symm.trans ((h.k22).trans (congrArg (_ * ·) a6)),
    b7.symm.trans ((h.k23).trans (congrArg (_ * ·) a7)),
    b8.symm.trans ((h.k33).trans (congrArg (_ * ·) a8)),
    b9.symm.trans ((h.w1).trans (congrArg (_ * ·) a9)),
    b10.symm.trans ((h.b22).trans (congrArg (_ * ·) a10)),
    b11.symm.trans ((h.b23).trans (congrArg (_ * ·) a11)),
    b12.symm.trans ((h.h22).trans (congrArg (_ * ·) a12)),
    b13.symm.trans ((h.h23).trans (congrArg (_ * ·) a13)),
    b14.symm.trans ((h.h33).trans (congrArg (_ * ·) a14))⟩

lemma Shifted.descend {J : DoubleNullJetData4} {κ t : ℝ} {w : Vec4} {c : Bool}
    (h : Shifted κ t w (cylPullbackJetData4 c J)) (hw : w ∈ cylSlab4 c) :
    Shifted κ t (cylToStereo4 c w) J := by
  obtain ⟨a,b,d,e,f,g,k,l,m,n,p,q,r,s,u⟩ := h
  simp only [cylPullbackJetData4] at a b d e f g k l m n p q r s u
  obtain ⟨g₁,g₂,g₃⟩ := scale_symmetric hw b d e
  obtain ⟨b₁,b₂⟩ := scale_vector hw f g
  obtain ⟨k₁,k₂,k₃⟩ := scale_symmetric hw k l m
  obtain ⟨v₁,v₂⟩ := scale_vector hw p q
  obtain ⟨h₁,h₂,h₃⟩ := scale_symmetric hw r s u
  constructor <;> rw [cyl_boost] <;> assumption

theorem Center.kerr {o : Vec4} (h : Center o) (b : ℝ) (hb : |b| < 1) (c : Bool) :
    ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT,
      Shifted (unitKerrKappa b) t z (unitKerrVacJet b hb c) := by
  filter_upwards [h.near] with z hz
  obtain ⟨w,rfl,hw,hw'⟩ := lift_disk c (unitKerrKappa b) hz.1 hz.2
  intro t ht
  exact ((shifted_cylinder b t w).congr hw (hw' t ht)
    (cylPullback_unitKerrVacJet_eq_on b hb c)).descend hw


end TruthMines.SubextremalKerrHorizonGluing.Pulse
