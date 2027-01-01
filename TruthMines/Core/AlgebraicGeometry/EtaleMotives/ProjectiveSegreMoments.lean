/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernMonicRelation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.WhitneyChowCoefficients
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeQuotientTwist
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ZeroSectionProjectiveClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleComplementMoments
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # All projective Segre moments and direct image by a quotient projectivization

Fulton, *Intersection Theory*, §§3.1–3.2: the inverse of the total Chern
class is recovered geometrically by pushforward of powers of the hyperplane
class. We use Grothendieck quotient projectivization (Fulton uses lines);
this accounts for the sign in degree i. For an exact sequence, the inverse
identity computes the pushforward through the closed quotient projectivization
without assuming a split sequence or an algebraically closed residue field. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Relative ProjectiveSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem integrate_relation {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (T : B →+ B) (F : A →+ B) (P : B →+ A) (r : ℕ) (b : ℕ → A)
    (h : ChernPolynomial.evaluate T F r b = 0) (l : ℕ) :
    ∑ i : Fin (r+1), ((-1:ℤ)^i.val) • P (T^[l+(r-i.val)] (F (b i.val))) = 0 := by
  have e := congrArg (fun x ↦ P (Columns.rep T l x)) h
  simp only [ChernPolynomial.evaluate,map_sum,map_zsmul,map_zero,Columns.rep_apply] at e
  simpa only [Function.iterate_add_apply] using e

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (E : X.Modules) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (r : ℕ) (he : HasLocalFrames E (r+1)) [_root_.AlgebraicGeometry.IsNoetherian X]
  [IsProper (Relative.projection E (r+1) he)] [Flat (Relative.projection E (r+1) he)]
  [_root_.AlgebraicGeometry.IsNoetherian (projectivization E (r+1) he)]

local notation "π" => Relative.projection E (r+1) he
local notation "H" => isPolarizedBundle E r he s
local notation "hL" => IsPolarizedBundle.rankOne r K π s _ H
local notation "hf" => polarized_pureDimension r K π s _ H
local notation "T" => Graded.cap (π ≫ s) hL
local notation "F" => Graded.pull π s (π ≫ s) rfl hf
local notation "P" => Graded.push π s (π ≫ s) rfl
local notation "J" => Graded.momentHom s π (π ≫ s) rfl hf hL

private theorem projectiveMomentRec (l : ℕ) (a : fieldChowFamily s) :
    ∑ i : Fin (r+2), ((-1:ℤ)^i.val) • (J (l+(r+1-i.val)))
      (chowChernFamily E s (r+1) he i.val a) = 0 :=
  integrate_relation T F P (r+1) _ (chowChern_monic E s r he a) l

private theorem projectiveMomentConvolution (l : ℕ) (a : fieldChowFamily s) :
    ∑ i ∈ Finset.range (l+2), ((-1:ℤ)^i) • J (r+(l+1-i))
      (chowChernFamily E s (r+1) he i a) = 0 := by
  let c (i : ℕ) := chowChernFamily E s (r+1) he i a
  let U (i : ℕ) := ((-1:ℤ)^i) • J (l+(r+1-i)) (c i)
  let V (i : ℕ) := ((-1:ℤ)^i) • J (r+(l+1-i)) (c i)
  let m := min (r+2) (l+2)
  have Hu : ∑ i ∈ Finset.range (r+2), U i = 0 := by
    rw [←Fin.sum_univ_eq_sum_range U]
    exact projectiveMomentRec E s r he l a
  have hr : Finset.range m ⊆ Finset.range (r+2) := Finset.range_mono (Nat.min_le_left ..)
  have hl : Finset.range m ⊆ Finset.range (l+2) := Finset.range_mono (Nat.min_le_right ..)
  change ∑ i ∈ Finset.range (l+2), V i = 0
  calc
    _ = ∑ i ∈ Finset.range m, V i := by
      symm; apply Finset.sum_subset hl
      intro i hi hm
      simp only [Finset.mem_range,m,lt_min_iff,not_and] at hi hm
      have hc : r+1 < i := by omega
      simp only [V,c,chowChernFamily_above_rank E s (r+1) he hc,AddMonoidHom.zero_apply,map_zero,smul_zero]
    _ = ∑ i ∈ Finset.range m, U i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range,m,lt_min_iff] at hi
      have hh : r+(l+1-i) = l+(r+1-i) := by omega
      simp only [U,V,hh]
    _ = ∑ i ∈ Finset.range (r+2), U i := by
      apply Finset.sum_subset hr
      intro i hi hm
      simp only [Finset.mem_range,m,lt_min_iff,not_and] at hi hm
      have hd : l+(r+1-i) < r := by omega
      have e := projective_moment_normalization r K π s hL hf H _ hd.le (c i)
      rw [ite_eq_right hd.ne] at e
      exact (congrArg (((-1:ℤ)^i) • ·) e).trans (smul_zero _)
    _ = 0 := Hu

/-- The geometric Segre series in the quotient convention: its coefficient of
degree i is (-1)^i times the push of the (r+i)-th hyperplane power on P(E)
after flat pullback, where the bundle has positive rank r+1. -/
private def geometricSegreAux : PowerSeries (AddMonoid.End (fieldChowFamily s)) :=
  PowerSeries.mk fun i ↦ ((-1:ℤ)^i) • J (r+i)

private theorem parityComplement (n i : ℕ) (hi : i ≤ n) :
    (-1:ℤ)^(n-i) = (-1:ℤ)^n*(-1:ℤ)^i := by
  have h : (-1:ℤ)^i*(-1:ℤ)^i=1 := by rw [←mul_pow]; norm_num
  calc
    _ = (-1:ℤ)^(n-i)*((-1:ℤ)^i*(-1:ℤ)^i) := by rw [h,mul_one]
    _ = _ := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hi]

/-- The actual projective Segre operations are inverse to the total Chern
class for composition on the integral Chow groups, in every degree. -/
private theorem geometricSegreAux_mul_totalChern :
    geometricSegreAux E s r he * totalChern s E (r+1) he = 1 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul]
  let b (z : ℕ × ℕ) := PowerSeries.coeff z.1 (geometricSegreAux E s r he) *
    PowerSeries.coeff z.2 (totalChern s E (r+1) he)
  change ∑ z ∈ Finset.antidiagonal n, b z = _
  rw [←Finset.Nat.sum_antidiagonal_swap (n := n) (f := b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only [b,Prod.swap]
  apply AddMonoidHom.ext
  intro a
  cases n with
  | zero =>
    simp only [Finset.sum_range_one,Nat.sub_zero,totalChern_coeff,chowChernFamily_zero,
      geometricSegreAux,PowerSeries.coeff_mk,pow_zero,Nat.add_zero,
      PowerSeries.coeff_one,ite_true]
    change (1:ℤ) • Graded.integrate π s (π ≫ s) rfl hf hL r a = a
    rw [one_zsmul]
    simpa only [ite_true] using projective_moment_normalization r K π s hL hf H r le_rfl a
  | succ l =>
    rw [PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero,ite_false,AddMonoidHom.zero_apply]
    rw [AddMonoidHom.finsetSum_apply]
    simp only [geometricSegreAux,PowerSeries.coeff_mk,totalChern_coeff]
    calc
      _ = ((-1:ℤ)^(l+1)) • (∑ i ∈ Finset.range (l+2), ((-1:ℤ)^i) •
        J (r+(l+1-i)) (chowChernFamily E s (r+1) he i a)) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        change ((-1:ℤ)^(l+1-i)) • (J (r+(l+1-i))) (chowChernFamily E s (r+1) he i a) = _
        rw [←mul_smul,←parityComplement (l+1) i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)]
      _ = 0 := by rw [projectiveMomentConvolution E s r he l a,smul_zero]

/-- Fulton’s total Segre series s(E) = c(E)⁻¹, at every finite rank including zero.
The signed hyperplane moments on the quotient projectivization compute its coefficients. -/
def totalSegre {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    [IsSeparated s] (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    PowerSeries (AddMonoid.End (fieldChowFamily s)) :=
  PowerSeries.invOfUnit (totalChern s E d h) 1

private theorem chern_constant {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [QuasiCompact s] [IsSeparated s] (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    PowerSeries.constantCoeff (totalChern s E d h) = 1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,totalChern_coeff,chowChernFamily_zero]; rfl

theorem totalChern_mul_totalSegre {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [QuasiCompact s] [IsSeparated s] (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    totalChern s E d h * totalSegre s E d h = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (chern_constant s E d h)

theorem totalSegre_mul_totalChern {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [QuasiCompact s] [IsSeparated s] (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    totalSegre s E d h * totalChern s E d h = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (chern_constant s E d h)

private theorem inverseAgreement {A : Type*} [Monoid A] {a b c : A}
    (h : a*b=1) (g : b*c=1) : a=c := by
  calc
    a = a*(b*c) := by rw [g,mul_one]
    _ = c := by rw [←mul_assoc,h,one_mul]

private theorem geometricSegreAux_eq : geometricSegreAux E s r he = totalSegre s E (r+1) he :=
  inverseAgreement (geometricSegreAux_mul_totalChern E s r he) (totalChern_mul_totalSegre s E (r+1) he)

private theorem inverseProduct {A : Type*} [Monoid A] {a b c d e : A}
    (h : a*b=1) (w : b=c*d) (g : d*e=1) : a*c=e := by
  apply inverseAgreement (b:=d) _ g
  rw [mul_assoc,←w,h]

theorem segre_shortExact_kernel {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [QuasiCompact s] [IsSeparated s] (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (k b : ℕ) (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hb : HasLocalFrames S.X₃ b) :
    totalSegre s S.X₂ (b+k) he * totalChern s S.X₁ k hk = totalSegre s S.X₃ b hb :=
  inverseProduct (A := PowerSeries (AddMonoid.End (fieldChowFamily s))) (totalSegre_mul_totalChern s S.X₂ (b+k) he) (totalChern_shortExact s S hs k b hk he hb)
    (totalChern_mul_totalSegre s S.X₃ b hb)

private theorem seriesRec_of_signed {A : Type*} [AddCommGroup A]
    (M N C : ℕ → AddMonoid.End A)
    (h : (PowerSeries.mk fun j ↦ ((-1:ℤ)^j) • M j) * (PowerSeries.mk C) =
      PowerSeries.mk fun j ↦ ((-1:ℤ)^j) • N j) (n : ℕ) (a : A) :
    ∑ i ∈ Finset.range (n+1), ((-1:ℤ)^i) • M (n-i) (C i a) = N n a := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mk] at hc
  let b (z : ℕ × ℕ) := PowerSeries.coeff z.1 (PowerSeries.mk fun j ↦ ((-1:ℤ)^j) • M j) *
    PowerSeries.coeff z.2 (PowerSeries.mk C)
  change ∑ z ∈ Finset.antidiagonal n, b z = _ at hc
  rw [←Finset.Nat.sum_antidiagonal_swap (n:=n) (f:=b),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  dsimp only [b,Prod.swap] at hc
  have ha := DFunLike.congr_fun hc a
  rw [AddMonoidHom.finsetSum_apply] at ha
  simp only [PowerSeries.coeff_mk] at ha
  have hh : ((-1:ℤ)^n) • (∑ i ∈ Finset.range (n+1), ((-1:ℤ)^i) • M (n-i) (C i a)) =
      ((-1:ℤ)^n) • N n a := by
    refine Eq.trans ?_ ha
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←mul_smul,←parityComplement n i (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi)]
    rfl
  have inv : ((-1:ℤ)^n)*((-1:ℤ)^n)=1 := by rw [←mul_pow]; norm_num
  have invh := congrArg (((-1:ℤ)^n) • ·) hh
  simpa only [←mul_smul,inv,one_zsmul] using invh

private theorem convertMoments {A : Type*} [AddCommGroup A]
    (M N C : ℕ → AddMonoid.End A) (b k : ℕ)
    (hm : ∀ t, t < b+k → ∀ v, M t v = 0) (hn : ∀ t, t < b → ∀ v, N t v = 0)
    (hc : ∀ t, k<t → ∀ v, C t v=0)
    (hconv : ∀ n a, ∑ i ∈ Finset.range (n+1), ((-1:ℤ)^i) • M ((b+k)+(n-i)) (C i a) = N (b+n) a)
    (j : ℕ) (a : A) :
    ∑ i : Fin (k+1), ((-1:ℤ)^i.val) • M (j+(k-i.val)) (C i.val a) = N j a := by
  let U (i : ℕ) := ((-1:ℤ)^i) • M (j+(k-i)) (C i a)
  change ∑ i : Fin (k+1), U i.val = _
  rw [Fin.sum_univ_eq_sum_range U]
  by_cases hj : j<b
  · rw [hn j hj,Finset.sum_eq_zero]
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [U,hm (j+(k-i)) (by omega),smul_zero]
  let n := j-b
  have hjn : j=b+n := by dsimp [n]; omega
  let V (i : ℕ) := ((-1:ℤ)^i) • M ((b+k)+(n-i)) (C i a)
  let m := min (k+1) (n+1)
  have hkm : Finset.range m ⊆ Finset.range (k+1) := Finset.range_mono (Nat.min_le_left ..)
  have hnm : Finset.range m ⊆ Finset.range (n+1) := Finset.range_mono (Nat.min_le_right ..)
  calc
    _ = ∑ i ∈ Finset.range m, U i := by
      symm; apply Finset.sum_subset hkm
      intro i hi hmi
      simp only [Finset.mem_range,m,lt_min_iff,not_and] at hi hmi
      simp only [U,hm (j+(k-i)) (by omega),smul_zero]
    _ = ∑ i ∈ Finset.range m, V i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range,m,lt_min_iff] at hi
      simp only [U,V,show j+(k-i)=(b+k)+(n-i) by omega]
    _ = ∑ i ∈ Finset.range (n+1), V i := by
      apply Finset.sum_subset hnm
      intro i hi hmi
      simp only [Finset.mem_range,m,lt_min_iff,not_and] at hi hmi
      simp only [V,hc i (by omega),map_zero,smul_zero]
    _ = _ := (hconv n a).trans (congrArg (fun t ↦ N t a) hjn.symm)


private theorem exactSegreRanks {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [QuasiCompact s] [IsSeparated s] (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (k b d : ℕ) (hd : d=b+k) (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ d) (hb : HasLocalFrames S.X₃ b) :
    totalSegre s S.X₂ d he * totalChern s S.X₁ k hk = totalSegre s S.X₃ b hb := by
  subst d
  exact segre_shortExact_kernel s S hs k b hk he hb

private theorem polynomialMoments {A B : Type*} [AddCommGroup A] [AddCommGroup B] (top : B →+ B) (fop : A →+ B)
    (pop : B →+ A) (r j : ℕ) (a : ℕ → A) :
    pop (top^[j] (ChernPolynomial.evaluate top fop r a)) =
      ∑ i : Fin (r+1), ((-1:ℤ)^i.val) • pop (top^[j+(r-i.val)] (fop (a i.val))) := by
  conv_lhs => rw [←Columns.rep_apply top j]
  simp only [ChernPolynomial.evaluate,map_sum,map_zsmul,Columns.rep_apply,Function.iterate_add_apply]

section QuotientPush
variable (S : ShortComplex X.Modules) (hs : S.ShortExact) (b k : ℕ)
  (hk : HasLocalFrames S.X₁ k) (hE : HasLocalFrames S.X₂ (b+k+1)) (hF : HasLocalFrames S.X₃ (b+1))
local notation "πE" => Relative.projection S.X₂ (b+k+1) hE
local notation "πF" => Relative.projection S.X₃ (b+1) hF
local notation "GE" => isPolarizedBundle S.X₂ (b+k) hE s
local notation "GF" => isPolarizedBundle S.X₃ b hF s
local notation "hLE" => IsPolarizedBundle.rankOne (b+k) K πE s _ GE
local notation "hLF" => IsPolarizedBundle.rankOne b K πF s _ GF
local notation "rE" => polarized_pureDimension (b+k) K πE s _ GE
local notation "rF" => polarized_pureDimension b K πF s _ GF
variable [X.IsSeparated]
  [IsProper (Relative.projection S.X₂ (b+k+1) hE)] [Flat (Relative.projection S.X₂ (b+k+1) hE)]
  [IsProper (Relative.projection S.X₃ (b+1) hF)] [Flat (Relative.projection S.X₃ (b+1) hF)]
  [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₂ (b+k+1) hE)]
  [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₃ (b+1) hF)] [Epi S.g]
local notation "jQ" => Projectivization.Quotient.map hE hF S.g
local notation "eqQ" => Projectivization.Quotient.map_over_assoc hE hF S.g s
local notation "TE" => Graded.cap (πE ≫ s) hLE
local notation "TF" => Graded.cap (πF ≫ s) hLF
local notation "FE" => Graded.pull πE s (πE ≫ s) rfl rE
local notation "FF" => Graded.pull πF s (πF ≫ s) rfl rF
local notation "PE" => Graded.push πE s (πE ≫ s) rfl
local notation "PF" => Graded.push πF s (πF ≫ s) rfl
local notation "JE" => Graded.momentHom s πE (πE ≫ s) rfl rE hLE
local notation "JF" => Graded.momentHom s πF (πF ≫ s) rfl rF hLF
local notation "LQ" => Graded.push jQ (πE ≫ s) (πF ≫ s) eqQ

omit [X.IsSeparated] [Epi S.g] in
include hs in
private theorem exactMomentSum (j : ℕ) (a : fieldChowFamily s) :
    ∑ i : Fin (k+1), ((-1:ℤ)^i.val) • JE (j+(k-i.val)) (chowChernFamily S.X₁ s k hk i.val a) = JF j a := by
  apply convertMoments JE JF (chowChernFamily S.X₁ s k hk) b k _ _ _ _ j a
  · intro t ht v
    change Graded.integrate πE s (πE ≫ s) rfl rE hLE t v=0
    simpa only [ite_eq_right ht.ne] using projective_moment_normalization (b+k) K πE s hLE rE GE t ht.le v
  · intro t ht v
    change Graded.integrate πF s (πF ≫ s) rfl rF hLF t v=0
    simpa only [ite_eq_right ht.ne] using projective_moment_normalization b K πF s hLF rF GF t ht.le v
  · intro t ht v
    rw [chowChernFamily_above_rank S.X₁ s k hk ht]; rfl
  · have hw : geometricSegreAux S.X₂ s (b+k) hE * totalChern s S.X₁ k hk = geometricSegreAux S.X₃ s b hF := by
      rw [geometricSegreAux_eq,geometricSegreAux_eq]
      exact exactSegreRanks s S hs k (b+1) (b+k+1) (by omega) hk hE hF
    exact seriesRec_of_signed (fun t ↦ JE (b+k+t)) (fun t ↦ JF (b+t)) (chowChernFamily S.X₁ s k hk) hw

omit [QuasiCompact s] [_root_.AlgebraicGeometry.IsNoetherian X]
  [Flat (Relative.projection S.X₂ (b+k+1) hE)] [Flat (Relative.projection S.X₃ (b+1) hF)] in
private theorem quotientPush_semiconj : Semiconj LQ TF TE := by
  intro w
  rw [←Graded.cap_iso (πF ≫ s) (Projectivization.Quotient.twistIso hE hF S.g)
    (isRankOneSchemeModule_pullback jQ hLE) hLF]
  exact Graded.push_cap jQ (πE ≫ s) (πF ≫ s) eqQ hLE w

include hs in
private theorem projectiveQuotientPush_aux (a : fieldChowFamily s) :
    LQ (FF a) = ChernPolynomial.evaluate TE FE k (fun i ↦ chowChernFamily S.X₁ s k hk i a) := by
  let y := LQ (FF a)
  let z := ChernPolynomial.evaluate TE FE k (fun i ↦ chowChernFamily S.X₁ s k hk i a)
  have htq := quotientPush_semiconj s S b k hE hF
  have cp (w : Graded.Family (πF ≫ s)) : PE (LQ w) = PF w := by
    rw [Graded.push_comp jQ πE s (πE ≫ s) rfl (πF ≫ s) eqQ]
    congr 2
    exact Projectivization.Quotient.map_over hE hF S.g
  apply sub_eq_zero.mp
  change y-z=0
  apply VectorTotalSpace.moments_detect (b+k) πE s hLE rE GE
  intro j _
  have ey : PE (TE^[j] y) = JF j a := by
    change PE (TE^[j] (LQ (FF a))) = _
    rw [←htq.iterate_right j,cp]
    rfl
  have ez : PE (TE^[j] z) = JF j a :=
    (polynomialMoments TE FE PE k j _).trans (exactMomentSum s S hs b k hk hE hF j a)
  rw [←Columns.rep_apply TE j, map_sub, map_sub,sub_eq_zero]
  simpa only [Columns.rep_apply] using ey.trans ez.symm
end QuotientPush

section Public
variable {K' : Type u} [Field K'] {Y : Scheme.{u}} (t : Y ⟶ Spec (.of K'))
  [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]

/-- On a positive-rank bundle the signed hyperplane moments on the honest
quotient projectivization give the geometric Segre operations. The factor
(-1)^i converts the moments of the dual bundle back to those of the bundle. -/
def geometricSegreSeries (V : Y.Modules) (r : ℕ) (hV : HasLocalFrames V (r+1)) :
    PowerSeries (AddMonoid.End (fieldChowFamily t)) := by
  let p := Relative.projection V (r+1) hV
  let pol := isPolarizedBundle V r hV t
  letI := noetherianOverField t
  letI : IsProper p := (pol.proper_flat _ _ _ _ _).1
  letI : Flat p := (pol.proper_flat _ _ _ _ _).2
  letI := noetherianOverField (p ≫ t)
  exact PowerSeries.mk fun i ↦ ((-1:ℤ)^i) •
    Graded.momentHom t p (p ≫ t) rfl (polarized_pureDimension r _ p t _ pol) (pol.rankOne r _ p t _) (r+i)

/-- The geometric Segre series is Fulton's inverse total Chern series. -/
theorem geometricSegreSeries_eq (V : Y.Modules) (r : ℕ) (hV : HasLocalFrames V (r+1)) :
    geometricSegreSeries t V r hV = totalSegre t V (r+1) hV := by
  let p := Relative.projection V (r+1) hV
  let pol := isPolarizedBundle V r hV t
  let := noetherianOverField t
  have : IsProper (Relative.projection V (r+1) hV) := (pol.proper_flat _ _ _ _ _).1
  have : Flat (Relative.projection V (r+1) hV) := (pol.proper_flat _ _ _ _ _).2
  let := noetherianOverField (p ≫ t)
  exact geometricSegreAux_eq V t r hV

/-- A coefficient of the inverse total Chern series, computed by the honest
hyperplane on the projective completion P(E ⊕ O). This uniform formula also
makes geometric sense at rank zero. -/
theorem totalSegre_coeff_completion (V : Y.Modules) (d : ℕ) (hV : HasLocalFrames V d)
    (i : ℕ) (a : fieldChowFamily t) :
    let hA := VectorTotalSpace.augmented_hasLocalFrames V d hV
    let piV := VectorTotalSpace.completionProjection V d hV
    let pol := isPolarizedBundle (VectorTotalSpace.augmented V) d hA t
    letI := noetherianOverField t
    letI : IsProper piV := (pol.proper_flat _ _ _ _ _).1
    letI : Flat piV := (pol.proper_flat _ _ _ _ _).2
    letI := noetherianOverField (piV ≫ t)
    PowerSeries.coeff i (totalSegre t V d hV) a =
      ((-1:ℤ)^i) • Graded.integrate piV t (piV ≫ t) rfl
        (polarized_pureDimension d K' piV t _ pol) (pol.rankOne d K' piV t _) (d+i) a := by
  let A := VectorTotalSpace.augmented V
  let hA := VectorTotalSpace.augmented_hasLocalFrames V d hV
  let p := VectorTotalSpace.completionProjection V d hV
  let pol := isPolarizedBundle A d hA t
  let := noetherianOverField t
  have : IsProper (Relative.projection A (d+1) hA) := (pol.proper_flat _ _ _ _ _).1
  have : Flat (Relative.projection A (d+1) hA) := (pol.proper_flat _ _ _ _ _).2
  have : _root_.AlgebraicGeometry.IsNoetherian (projectivization A (d+1) hA) := noetherianOverField (p ≫ t)
  have eqs : totalSegre t V d hV = geometricSegreAux A t d hA := by
    rw [geometricSegreAux_eq,totalSegre,totalSegre,VectorTotalSpace.augmented_totalChern V d hV t]
  rw [eqs,geometricSegreAux,PowerSeries.coeff_mk]
  rfl

/-- The projective direct image through P(F) → P(E), expressed in the usual
positive hyperplane basis. It is the signed Chern polynomial of the kernel
applied to the base input, with each positive hyperplane column carried
to the same power on the target. See Fulton, Example 3.2.17. -/
theorem projectiveQuotientPush_of_exact (S : ShortComplex Y.Modules) (hs : S.ShortExact) (b k : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k+1)) (hF0 : HasLocalFrames S.X₃ (b+1))
    (a : fieldChowFamily t) (m : ℕ := 0) :
    letI := hs.epi_g
    letI := noetherianOverField t
    letI : Y.IsSeparated := ⟨by rw [←terminal.comp_from t]; infer_instance⟩
    let piE := Relative.projection S.X₂ (b+k+1) he
    let piF := Relative.projection S.X₃ (b+1) hF0
    let ePol := isPolarizedBundle S.X₂ (b+k) he t
    let fPol := isPolarizedBundle S.X₃ b hF0 t
    letI : IsProper piE := (ePol.proper_flat _ _ _ _ _).1
    letI : Flat piE := (ePol.proper_flat _ _ _ _ _).2
    letI : IsProper piF := (fPol.proper_flat _ _ _ _ _).1
    letI : Flat piF := (fPol.proper_flat _ _ _ _ _).2
    letI := noetherianOverField (piE ≫ t)
    letI := noetherianOverField (piF ≫ t)
    Graded.push (Projectivization.Quotient.map he hF0 S.g) (piE ≫ t) (piF ≫ t)
      (Projectivization.Quotient.map_over_assoc he hF0 S.g t)
      ((Graded.cap (piF ≫ t) (fPol.rankOne b K' piF t _))^[m]
        (Graded.pull piF t (piF ≫ t) rfl (polarized_pureDimension b K' piF t _ fPol) a)) =
      (Graded.cap (piE ≫ t) (ePol.rankOne (b+k) K' piE t _))^[m]
      (ChernPolynomial.evaluate (Graded.cap (piE ≫ t) (ePol.rankOne (b+k) K' piE t _))
        (Graded.pull piE t (piE ≫ t) rfl (polarized_pureDimension (b+k) K' piE t _ ePol))
        k (fun z ↦ chowChernFamily S.X₁ t k hk z a)) := by
  dsimp only
  let := hs.epi_g
  let := noetherianOverField t
  have : Y.IsSeparated := ⟨by rw [←terminal.comp_from t]; infer_instance⟩
  let ePol := isPolarizedBundle S.X₂ (b+k) he t
  let fPol := isPolarizedBundle S.X₃ b hF0 t
  have : IsProper (Relative.projection S.X₂ (b+k+1) he) := (ePol.proper_flat _ _ _ _ _).1
  have : Flat (Relative.projection S.X₂ (b+k+1) he) := (ePol.proper_flat _ _ _ _ _).2
  have : IsProper (Relative.projection S.X₃ (b+1) hF0) := (fPol.proper_flat _ _ _ _ _).1
  have : Flat (Relative.projection S.X₃ (b+1) hF0) := (fPol.proper_flat _ _ _ _ _).2
  let := noetherianOverField (Relative.projection S.X₂ (b+k+1) he ≫ t)
  let := noetherianOverField (Relative.projection S.X₃ (b+1) hF0 ≫ t)
  rw [(quotientPush_semiconj t S b k he hF0).iterate_right m,
    projectiveQuotientPush_aux t S hs b k hk he hF0 a]
end Public

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
