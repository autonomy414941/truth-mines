/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Degree-two inflation–restriction

The degree-two inflation–restriction exact sequence when the subgroup
H¹ vanishes (Milne, *Class Field Theory*, II, Proposition 1.34), for
Mathlib's native group cohomology.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section

open groupCohomology


namespace CochainDescent

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The native degree-two coboundary formula. -/
abbrev delta (b : G → A) (p : G × G) : A :=
  p.1 • b p.2 - b (p.1 * p.2) + b p.1

theorem delta_isCocycle (b : G → A) : IsCocycle₂ (delta b) := by
  intro g h j
  simp only [delta,smul_add,smul_sub,mul_smul,mul_assoc]
  abel

/-- Subtracting a native coboundary preserves the native 2-cocycle condition. -/
theorem sub_delta_isCocycle (c : G × G → A) (hc : IsCocycle₂ c) (b : G → A) :
    IsCocycle₂ (c - delta b) := by
  intro g h j
  change (c (g*h,j) - delta b (g*h,j)) + (c (g,h) - delta b (g,h)) =
    g • (c (h,j) - delta b (h,j)) + (c (g,h*j) - delta b (g,h*j))
  calc
    _ = (c (g*h,j) + c (g,h)) - (delta b (g*h,j) + delta b (g,h)) := by abel
    _ = (g • c (h,j) + c (g,h*j)) - (g • delta b (h,j) + delta b (g,h*j)) := by
      rw [hc g h j,delta_isCocycle b g h j]
    _ = _ := by rw [smul_sub]; abel

section Normal

variable (N : Subgroup G) [N.Normal]

/-- The commutation defect for the lift of r across the split subgroup. -/
def defect (c : G × G → A) (r : G) (x : N) : A :=
  c (r,r⁻¹ * x.val * r) - c (x.val,r)

private theorem invConj_mul (r x y : G) :
    r⁻¹ * (x * y) * r = (r⁻¹ * x * r) * (r⁻¹ * y * r) := by group

/-- After restricting a degree-two cocycle to zero on the normal subgroup,
the commutation defect is a genuine degree-one cocycle on that subgroup. -/
theorem defect_isCocycle (c : G × G → A) (hc : IsCocycle₂ c)
    (hN : ∀ x y : N, c (x.val,y.val) = 0) (r : G) : IsCocycle₁ (defect N c r) := by
  intro x y
  let s := r⁻¹ * x.val * r
  let t := r⁻¹ * y.val * r
  have hs : s ∈ N := by simpa only [s,inv_inv] using ‹N.Normal›.conj_mem x.val x.prop r⁻¹
  have ht : t ∈ N := by simpa only [t,inv_inv] using ‹N.Normal›.conj_mem y.val y.prop r⁻¹
  have hst : s * t = r⁻¹ * (x.val * y.val) * r := (invConj_mul r x.val y.val).symm
  have hrs : r * s = x.val * r := by dsimp [s]; group
  have hrt : r * t = y.val * r := by dsimp [t]; group
  have h₁ := hc r s t
  rw [hN ⟨s,hs⟩ ⟨t,ht⟩,smul_zero,zero_add,hrs] at h₁
  have h₂ := hc x.val r t
  rw [hrt] at h₂
  have h₃ := hc x.val y.val r
  rw [hN x y,add_zero] at h₃
  change c (r,r⁻¹*(x.val*y.val)*r) - c (x.val*y.val,r) =
    x.val • (c (r,t) - c (y.val,r)) + (c (r,s) - c (x.val,r))
  rw [← hst,← h₁,h₃,smul_sub]
  calc
    _ = (c (x.val*r,t) + c (x.val,r)) + c (r,s) -
          (x.val • c (y.val,r) + c (x.val,y.val*r)) - c (x.val,r) := by abel
    _ = _ := by rw [h₂]; abel

end Normal


end CochainDescent

end

section

open groupCohomology CochainDescent

open scoped Classical

namespace MixedGauge

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (N : Subgroup G) [N.Normal]

abbrev quotientMap := QuotientGroup.mk' N

def sectionRep (q : G ⧸ N) : G :=
  if q = 1 then 1 else (QuotientGroup.mk'_surjective N q).choose

@[simp] theorem sectionRep_one : sectionRep N 1 = 1 := by
  simp [sectionRep]

@[simp] theorem quotientMap_sectionRep (q : G ⧸ N) : quotientMap N (sectionRep N q) = q := by
  by_cases h : q = 1
  · rw [sectionRep,ite_eq_left h,map_one,h]
  · rw [sectionRep,ite_eq_right h]
    exact (QuotientGroup.mk'_surjective N q).choose_spec

abbrev componentNVal (g : G) : G := g * (sectionRep N (quotientMap N g))⁻¹

def componentN (g : G) : N :=
  ⟨componentNVal N g, (QuotientGroup.eq_one_iff _).1 (by
    change (quotientMap N) (componentNVal N g) = 1
    rw [map_mul,map_inv,quotientMap_sectionRep,mul_inv_cancel])⟩

@[simp] theorem componentN_mul_sectionRep (g : G) :
    (componentN N g).val * sectionRep N (quotientMap N g) = g := by
  change g * (sectionRep N (quotientMap N g))⁻¹ * sectionRep N (quotientMap N g) = g
  group

@[simp] theorem componentN_sectionRep (q : G ⧸ N) : componentN N (sectionRep N q) = 1 := by
  apply Subtype.ext
  change sectionRep N q * (sectionRep N (quotientMap N (sectionRep N q)))⁻¹ = 1
  rw [quotientMap_sectionRep,mul_inv_cancel]

theorem quotientMap_mul_N (n : N) (g : G) :
    quotientMap N (n.val * g) = quotientMap N g := by
  rw [map_mul, show quotientMap N n.val = 1 from (QuotientGroup.eq_one_iff _).2 n.prop, one_mul]

theorem componentN_mul_N (n : N) (g : G) :
    componentN N (n.val * g) = n * componentN N g := by
  apply Subtype.ext
  change n.val * g * (sectionRep N (quotientMap N (n.val * g)))⁻¹ =
    n.val * (g * (sectionRep N (quotientMap N g))⁻¹)
  rw [quotientMap_mul_N,mul_assoc]

/-- Hilbert 90's cochain assertion makes the normalization across both
mixed argument positions possible. The output coboundary changes no
native degree-two class. -/
theorem exists_mixed_zero_representative
    (c : G × G → A) (hc : IsCocycle₂ c)
    (hN : ∀ x y : N, c (x.val,y.val) = 0)
    (h90 : ∀ d : N → A, IsCocycle₁ d → IsCoboundary₁ d) :
    ∃ b : G → A, (∀ n : N, b n.val = 0) ∧
      (∀ (n : N) g, (c - delta b) (n.val,g) = 0) ∧
      (∀ g (n : N), (c - delta b) (g,n.val) = 0) := by
  have hc₀ : c (1,1) = 0 := hN 1 1
  have hLeft₀ (g : G) : c (1,g) = 0 := (map_one_fst_of_isCocycle₂ hc g).trans hc₀
  have hRight₀ (g : G) : c (g,1) = 0 := by rw [map_one_snd_of_isCocycle₂ hc,hc₀,smul_zero]
  have haEx (q : G ⧸ N) : ∃ x : A, ∀ n : N,
      defect N c (sectionRep N q) n = x - n.val • x := by
    obtain ⟨x,hx⟩ := h90 _ (defect_isCocycle N c hc hN (sectionRep N q))
    refine ⟨-x,fun n => ?_⟩
    have hh : n.val • x - x = defect N c (sectionRep N q) n := hx n
    rw [← hh,smul_neg]
    abel
  let a (q : G ⧸ N) : A := if q = 1 then 0 else (haEx q).choose
  have haOne : a 1 = 0 := by simp [a]
  have ha (q : G ⧸ N) (n : N) :
      defect N c (sectionRep N q) n = a q - n.val • a q := by
    by_cases h : q = 1
    · subst q
      rw [haOne,sectionRep_one,smul_zero,sub_self]
      change c (1, (1 : G)⁻¹ * n.val * 1) - c (n.val,1) = 0
      rw [hLeft₀,hRight₀,sub_self]
    · simp only [a,ite_eq_right h]
      exact (haEx q).choose_spec n
  let b (g : G) : A :=
    (componentN N g).val • a (quotientMap N g) -
      c ((componentN N g).val,sectionRep N (quotientMap N g))
  have hbN (n : N) : b n.val = 0 := by
    change (componentN N n.val).val • a (quotientMap N n.val) -
      c ((componentN N n.val).val,sectionRep N (quotientMap N n.val)) = 0
    rw [show quotientMap N n.val = 1 from (QuotientGroup.eq_one_iff _).2 n.prop,
      haOne,smul_zero,sectionRep_one,hRight₀,sub_self]
  have hbR (q : G ⧸ N) : b (sectionRep N q) = a q := by
    change (componentN N (sectionRep N q)).val • a (quotientMap N (sectionRep N q)) -
      c ((componentN N (sectionRep N q)).val,sectionRep N (quotientMap N (sectionRep N q))) = _
    rw [componentN_sectionRep,quotientMap_sectionRep]
    change (1 : G) • a q - c (1,sectionRep N q) = _
    rw [one_smul,hLeft₀,sub_zero]
  let c' := c - delta b
  have hc' : IsCocycle₂ c' := sub_delta_isCocycle c hc b
  have hL (n : N) (g : G) : c' (n.val,g) = 0 := by
    let r := sectionRep N (quotientMap N g)
    let t := componentN N g
    have ht : t.val * r = g := componentN_mul_sectionRep N g
    have hb₁ : b (n.val*g) = (n.val * t.val) • a (quotientMap N g) - c (n.val*t.val,r) := by
      change (componentN N (n.val*g)).val • a (quotientMap N (n.val*g)) -
        c ((componentN N (n.val*g)).val,sectionRep N (quotientMap N (n.val*g))) = _
      rw [componentN_mul_N,quotientMap_mul_N]
      rfl
    have hh := hc n.val t.val r
    rw [hN n t,add_zero,ht] at hh
    change c (n.val,g) - (n.val • b g - b (n.val*g) + b n.val) = 0
    apply sub_eq_zero.mpr
    rw [hbN,add_zero,hb₁]
    change c (n.val,g) = n.val • (t.val • a (quotientMap N g) - c (t.val,r)) -
        ((n.val*t.val) • a (quotientMap N g) - c (n.val*t.val,r))
    rw [smul_sub,mul_smul,hh]
    abel
  have hRrep (q : G ⧸ N) (n : N) : c' (sectionRep N q,n.val) = 0 := by
    let r := sectionRep N q
    let m : N := ⟨r * n.val * r⁻¹, ‹N.Normal›.conj_mem n.val n.prop r⟩
    have hrm : r * n.val = m.val * r := by dsimp [m]; group
    have hmr : r⁻¹ * m.val * r = n.val := by dsimp [m]; group
    have hdef := ha q m
    change c (r,r⁻¹*m.val*r) - c (m.val,r) = a q - m.val • a q at hdef
    rw [hmr] at hdef
    have hδ : c' (r,n.val) - c' (m.val,r) = 0 := by
      change (c (r,n.val) - (r • b n.val - b (r*n.val) + b r)) -
        (c (m.val,r) - (m.val • b r - b (m.val*r) + b m.val)) = 0
      have hrb : b r = a q := hbR q
      rw [hbN,hbN,smul_zero,hrm,hrb]
      calc
        _ = (c (r,n.val) - c (m.val,r)) - (a q - m.val • a q) := by abel
        _ = 0 := by rw [hdef,sub_self]
    exact sub_eq_zero.mp hδ |>.trans (hL m r)
  refine ⟨b,hbN,hL,fun g n => ?_⟩
  let r := sectionRep N (quotientMap N g)
  let t := componentN N g
  have hh := hc' t.val r n.val
  rw [hL t r,hL t (r*n.val),hRrep (quotientMap N g) n,add_zero,smul_zero,add_zero,
    componentN_mul_sectionRep] at hh
  exact hh


end MixedGauge

end

section

open groupCohomology CochainDescent MixedGauge


namespace QuotientDescent

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (N : Subgroup G) [N.Normal]

/-- A cocycle vanishing in both mixed positions is the inflation of
a quotient cocycle with values fixed by the normal subgroup. This
form keeps the quotient action explicit on representatives. -/
theorem mixed_zero_quotient_factor (c : G × G → A) (hc : IsCocycle₂ c)
    (hL : ∀ (n : N) g, c (n.val,g) = 0) (hR : ∀ g (n : N), c (g,n.val) = 0) :
    ∃ d : (G ⧸ N) × (G ⧸ N) → A,
      (∀ g h, d (quotientMap N g,quotientMap N h) = c (g,h)) ∧
      (∀ (n : N) x y, n.val • d (x,y) = d (x,y)) ∧
      (∀ g h j : G,
        d (quotientMap N g * quotientMap N h,quotientMap N j) +
        d (quotientMap N g,quotientMap N h) =
        g • d (quotientMap N h,quotientMap N j) +
        d (quotientMap N g,quotientMap N h * quotientMap N j)) := by
  have hr₂ (g h : G) (n : N) : c (g,h * n.val) = c (g,h) := by
    have hh := hc g h n.val
    rw [hR,hR,zero_add,smul_zero,zero_add] at hh
    exact hh.symm
  have hr₁ (g : G) (n : N) (h : G) : c (g * n.val,h) = c (g,h) := by
    have hh := hc g n.val h
    rw [hR,hL,add_zero,smul_zero,zero_add] at hh
    let m : N := ⟨h⁻¹ * n.val * h, by
      simpa only [inv_inv] using ‹N.Normal›.conj_mem n.val n.prop h⁻¹⟩
    have hnm : n.val * h = h * m.val := by dsimp [m]; group
    exact hh.trans ((congrArg (fun t => c (g,t)) hnm).trans (hr₂ g h m))
  have hFix (n : N) (g h : G) : n.val • c (g,h) = c (g,h) := by
    have hh := hc n.val g h
    rw [hL,hL,add_zero,add_zero] at hh
    let m : N := ⟨g⁻¹ * n.val * g, by
      simpa only [inv_inv] using ‹N.Normal›.conj_mem n.val n.prop g⁻¹⟩
    have hnm : n.val * g = g * m.val := by dsimp [m]; group
    exact hh.symm.trans ((congrArg (fun t => c (t,h)) hnm).trans (hr₁ g m h))
  let d (p : (G ⧸ N) × (G ⧸ N)) := c (sectionRep N p.1,sectionRep N p.2)
  have hFact (g h : G) : d (quotientMap N g,quotientMap N h) = c (g,h) := by
    obtain ⟨t,ht,htg⟩ := (QuotientGroup.mk'_eq_mk' (N := N)).1
      (quotientMap_sectionRep N (quotientMap N g))
    obtain ⟨s,hs,hsh⟩ := (QuotientGroup.mk'_eq_mk' (N := N)).1
      (quotientMap_sectionRep N (quotientMap N h))
    change c (sectionRep N (quotientMap N g),sectionRep N (quotientMap N h)) = c (g,h)
    let t₀ : N := ⟨t,ht⟩
    let s₀ : N := ⟨s,hs⟩
    calc
      _ = c (sectionRep N (quotientMap N g) * t₀.val,sectionRep N (quotientMap N h)) :=
        (hr₁ _ t₀ _).symm
      _ = c (sectionRep N (quotientMap N g) * t₀.val,sectionRep N (quotientMap N h) * s₀.val) :=
        (hr₂ _ _ s₀).symm
      _ = c (g,h) := congrArg₂ (fun x y => c (x,y)) htg hsh
  refine ⟨d,hFact,fun n x y => hFix n (sectionRep N x) (sectionRep N y),?_⟩
  intro g h j
  rw [← (quotientMap N).map_mul g h,← (quotientMap N).map_mul h j,hFact,hFact,hFact,hFact]
  exact hc g h j

/-- If a native class restricts to a coboundary and H¹ of the kernel
vanishes, an inflated quotient cocycle represents the original class. -/
theorem relative_H2_kernel_at_cochain
    (c : G × G → A) (hc : IsCocycle₂ c)
    (hcN : IsCoboundary₂ (fun p : N × N => c (p.1.val,p.2.val)))
    (h90 : ∀ d : N → A, IsCocycle₁ d → IsCoboundary₁ d) :
    ∃ (b : G → A) (d : (G ⧸ N) × (G ⧸ N) → A),
      (∀ g h, d (quotientMap N g,quotientMap N h) = (c - delta b) (g,h)) ∧
      (∀ (n : N) x y, n.val • d (x,y) = d (x,y)) ∧
      (∀ g h j : G,
        d (quotientMap N g * quotientMap N h,quotientMap N j) +
        d (quotientMap N g,quotientMap N h) =
        g • d (quotientMap N h,quotientMap N j) +
        d (quotientMap N g,quotientMap N h * quotientMap N j)) := by
  classical
  obtain ⟨a,ha⟩ := hcN
  let b (g : G) : A := if hg : g ∈ N then a ⟨g,hg⟩ else 0
  have hb (n : N) : b n.val = a n := by simp [b,n.prop]
  let c₀ := c - delta b
  have hc₀ := sub_delta_isCocycle c hc b
  have hz (n m : N) : c₀ (n.val,m.val) = 0 := by
    change c (n.val,m.val) - (n.val • b m.val - b (n*m).val + b n.val) = 0
    rw [hb,hb,hb]
    exact sub_eq_zero.mpr (ha n m).symm
  obtain ⟨b',_,hL,hR⟩ := exists_mixed_zero_representative N c₀ hc₀ hz h90
  obtain ⟨d,hd,hFix,hCoc⟩ := mixed_zero_quotient_factor N (c₀ - delta b')
    (sub_delta_isCocycle c₀ hc₀ b') hL hR
  refine ⟨b + b',d,fun g h => (hd g h).trans ?_,hFix,hCoc⟩
  change (c (g,h) - (g • b h - b (g*h) + b g)) -
      (g • b' h - b' (g*h) + b' g) =
    c (g,h) - (g • (b h + b' h) - (b (g*h) + b' (g*h)) + (b g + b' g))
  rw [smul_add]
  abel


end QuotientDescent

end

section

open groupCohomology CochainDescent MixedGauge


namespace InflationCochain

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (N : Subgroup G) [N.Normal]

/-- The actual coboundary witness descends after correcting by the
Hilbert-90 solution on the kernel. No normalized-cocycle assumption
on the input class is needed. -/
theorem descend_coboundary_witness
    (d : (G ⧸ N) × (G ⧸ N) → A)
    (hFix : ∀ (n : N) x y, n.val • d (x,y) = d (x,y))
    (b : G → A) (hb : ∀ g h, delta b (g,h) = d (quotientMap N g,quotientMap N h))
    (h90 : ∀ f : N → A, IsCocycle₁ f → IsCoboundary₁ f) :
    ∃ u : (G ⧸ N) → A, (∀ (n : N) q, n.val • u q = u q) ∧
      (∀ g h : G, g • u (quotientMap N h) - u (quotientMap N (g*h)) + u (quotientMap N g) =
        d (quotientMap N g,quotientMap N h)) := by
  let b₀ : A := b 1
  let b₁ (g : G) := b g - b₀
  have hAtOne : d (1,1) = b₀ := by simpa [delta,b₀] using (hb 1 1).symm
  have hFix₀ (n : N) : n.val • b₀ = b₀ := by
    rw [← hAtOne]
    exact hFix n 1 1
  have hQuotN (n : N) : quotientMap N n.val = 1 := (QuotientGroup.eq_one_iff _).2 n.prop
  have hOneL (g : G) : d (1,quotientMap N g) = b₀ := by
    simpa [delta,b₀] using (hb 1 g).symm
  have hOneR (g : G) : d (quotientMap N g,1) = g • b₀ := by
    simpa [delta,b₀] using (hb g 1).symm
  have hδ₁ (g h : G) : delta b₁ (g,h) = d (quotientMap N g,quotientMap N h) - g • b₀ := by
    rw [← hb]
    simp only [delta,b₁,smul_sub]
    abel
  have hLeft (n : N) (g : G) : delta b₁ (n.val,g) = 0 := by
    rw [hδ₁,hQuotN,hOneL,hFix₀,sub_self]
  have hRight (g : G) (n : N) : delta b₁ (g,n.val) = 0 := by
    rw [hδ₁,hQuotN,hOneR,sub_self]
  have hCB : IsCocycle₁ (fun n : N => b₁ n.val) := by
    intro n m
    change b₁ (n.val*m.val) = n.val • b₁ m.val + b₁ n.val
    calc
      _ = n.val • b₁ m.val + b₁ n.val - delta b₁ (n.val,m.val) := by
        simp only [delta]
        abel
      _ = _ := by rw [hLeft,sub_zero]
  obtain ⟨z,hz⟩ := h90 _ hCB
  let a (g : G) : A := b₁ g - (g • z - z)
  have haN (n : N) : a n.val = 0 := sub_eq_zero.mpr (hz n).symm
  have hδa (g h : G) : delta a (g,h) = delta b₁ (g,h) := by
    simp only [delta,a,smul_sub,mul_smul]
    abel
  have hCoset (g : G) (n : N) : a (g*n.val) = a g := by
    calc
      _ = a g - delta a (g,n.val) := by simp only [delta,haN,smul_zero,zero_sub]; abel
      _ = _ := by rw [hδa,hRight,sub_zero]
  have hFixA (n : N) (g : G) : n.val • a g = a g := by
    let m : N := ⟨g⁻¹*n.val*g,by simpa only [inv_inv] using ‹N.Normal›.conj_mem n.val n.prop g⁻¹⟩
    have hnm : n.val*g = g*m.val := by dsimp [m]; group
    calc
      _ = a (n.val*g) + delta a (n.val,g) := by simp only [delta,haN,add_zero]; abel
      _ = a (n.val*g) := by rw [hδa,hLeft,add_zero]
      _ = _ := (congrArg a hnm).trans (hCoset g m)
  have hRep (g : G) : a (sectionRep N (quotientMap N g)) = a g := by
    obtain ⟨m,hm,hmg⟩ := (QuotientGroup.mk'_eq_mk' (N := N)).1
      (quotientMap_sectionRep N (quotientMap N g))
    exact (hCoset _ ⟨m,hm⟩).symm.trans (congrArg a hmg)
  let u (q : G ⧸ N) : A := a (sectionRep N q) + b₀
  refine ⟨u,fun n q => ?_,fun g h => ?_⟩
  · change n.val • (a (sectionRep N q) + b₀) = a (sectionRep N q) + b₀
    rw [smul_add,hFixA,hFix₀]
  · change g • (a (sectionRep N (quotientMap N h)) + b₀) -
      (a (sectionRep N (quotientMap N (g*h))) + b₀) +
      (a (sectionRep N (quotientMap N g)) + b₀) = _
    rw [hRep,hRep,hRep,smul_add]
    calc
      _ = delta a (g,h) + g • b₀ := by simp only [delta]; abel
      _ = _ := by rw [hδa,hδ₁,sub_add_cancel]


end InflationCochain

end

section

open CategoryTheory Rep groupCohomology
open CochainDescent MixedGauge QuotientDescent InflationCochain

namespace FiniteInflation

variable {k G : Type} [CommRing k] [Group G]
variable (V : Rep k G) (N : Subgroup G) [N.Normal]

-- Use the underlying action only to apply the abstract cochain lemmas.
local instance : DistribMulAction G V where
  smul g a := V.ρ g a
  one_smul a := congrArg (fun f : Module.End k V => f a) (map_one V.ρ)
  mul_smul g h a := congrArg (fun f : Module.End k V => f a) (map_mul V.ρ g h)
  smul_zero g := map_zero (V.ρ g)
  smul_add g a b := map_add (V.ρ g) a b

omit [N.Normal] in
private theorem coboundary_of_h1_zero
    (h90 : Subsingleton (H1 (res N.subtype V)))
    (d : N → V) (hd : IsCocycle₁ d) : IsCoboundary₁ d := by
  let z : cocycles₁ (res N.subtype V) := ⟨d, (mem_cocycles₁_iff (A := res N.subtype V) d).2 hd⟩
  have hz : H1π (res N.subtype V) z = 0 := h90.elim _ _
  obtain ⟨a, ha⟩ := (H1π_eq_zero_iff z).1 hz
  exact ⟨a, fun n => congrFun ha n⟩

private theorem native_H2_kernel_le_inflation_range
    (h90 : Subsingleton (H1 (res N.subtype V)))
    (x : H2 V) (hx : (HInfRes V N 2).g x = 0) :
    ∃ y : H2 (V.quotientToInvariants N), (HInfRes V N 2).f y = x := by
  revert hx
  induction x using H2_induction_on with
  | _ c =>
    intro hx
    let cN := mapCocycles₂ N.subtype (𝟙 (res N.subtype V)) c
    have hzN : H2π (res N.subtype V) cN = 0 :=
      (H2π_comp_map_apply N.subtype (𝟙 (res N.subtype V)) c).symm.trans hx
    let cA : G × G → V := c
    have hcN : IsCoboundary₂ (fun p : N × N => cA (p.1.val,p.2.val)) := by
      obtain ⟨b, hb⟩ := (H2π_eq_zero_iff cN).1 hzN
      exact ⟨b, fun n m => congrFun hb (n,m)⟩
    have hc : IsCocycle₂ cA := (mem_cocycles₂_iff cA).1 c.prop
    obtain ⟨b,d,hd,hFix,hCoc⟩ := relative_H2_kernel_at_cochain N cA hc hcN
      (coboundary_of_h1_zero V N h90)
    let d₀ (p : (G ⧸ N) × (G ⧸ N)) : V.quotientToInvariants N :=
      ⟨d p, fun n => hFix n p.1 p.2⟩
    have hd₀ : d₀ ∈ cocycles₂ (V.quotientToInvariants N) := by
      apply (mem_cocycles₂_iff d₀).2
      intro g h j
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
      obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N h
      obtain ⟨j,rfl⟩ := QuotientGroup.mk'_surjective N j
      apply Subtype.ext
      exact hCoc g h j
    let D : cocycles₂ (V.quotientToInvariants N) := ⟨d₀,hd₀⟩
    let iD := mapCocycles₂ (quotientMap N) (Rep.ofHom (V.ρ.quotientToInvariants_lift N)) D
    have he : H2π V c = H2π V iD := by
      apply (H2π_eq_iff c iD).2
      refine ⟨b,funext (fun p => ?_)⟩
      rcases p with ⟨g,h⟩
      change delta b (g,h) = cA (g,h) - d (quotientMap N g,quotientMap N h)
      rw [hd]
      change delta b (g,h) = cA (g,h) - (cA (g,h) - delta b (g,h))
      abel
    exact ⟨H2π _ D, (H2π_comp_map_apply _ _ D).trans he.symm⟩

private theorem native_inflation_eq_zero_iff
    (h90 : Subsingleton (H1 (res N.subtype V)))
    (Y : H2 (V.quotientToInvariants N)) :
    (HInfRes V N 2).f Y = 0 ↔ Y = 0 := by
  refine ⟨fun h => ?_,?_⟩
  · revert h
    induction Y using H2_induction_on with
    | _ d =>
      intro hi
      let f := quotientMap N
      let iD := mapCocycles₂ f (Rep.ofHom (V.ρ.quotientToInvariants_lift N)) d
      have hz : H2π V iD = 0 :=
        (H2π_comp_map_apply _ _ d).symm.trans hi
      let dA (p : (G ⧸ N) × (G ⧸ N)) : V := (d p : V.quotientToInvariants N).val
      have hFix (n : N) (u v : G ⧸ N) : n.val • dA (u,v) = dA (u,v) :=
        ((d (u,v) : V.quotientToInvariants N).prop n)
      obtain ⟨b,hb⟩ := (H2π_eq_zero_iff iD).1 hz
      have hb' (g h : G) : delta b (g,h) = dA (f g,f h) := congrFun hb (g,h)
      obtain ⟨u,hU,hD⟩ := descend_coboundary_witness N dA hFix b hb'
        (coboundary_of_h1_zero V N h90)
      let u₀ (q : G ⧸ N) : V.quotientToInvariants N := ⟨u q,fun n => hU n q⟩
      apply (H2π_eq_zero_iff d).2
      refine ⟨u₀,funext (fun p => ?_)⟩
      rcases p with ⟨g,h⟩
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
      obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N h
      apply Subtype.ext
      change g • u (f h) - u (f g * f h) + u (f g) = dA (f g,f h)
      rw [← f.map_mul]
      exact hD g h
  · rintro rfl
    exact map_zero _

/-- The existing Mathlib inflation–restriction short complex in degree two
is exact, with injective inflation, under the native degree-one vanishing
hypothesis. The coefficient representation and both maps are Mathlib's. -/
theorem native_H2_inflation_restriction
    (h90 : Subsingleton (H1 (res N.subtype V))) :
    Function.Injective (HInfRes V N 2).f ∧ (HInfRes V N 2).Exact := by
  refine ⟨fun x y h => ?_,?_⟩
  · apply sub_eq_zero.mp
    apply (native_inflation_eq_zero_iff V N h90 (x-y)).1
    rw [map_sub,h,sub_self]
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    intro x
    refine ⟨native_H2_kernel_le_inflation_range V N h90 x,?_⟩
    rintro ⟨y,rfl⟩
    exact congrArg (fun f => f y) (HInfRes V N 2).zero

end FiniteInflation

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
