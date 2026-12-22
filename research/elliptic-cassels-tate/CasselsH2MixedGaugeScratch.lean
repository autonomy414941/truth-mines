import CasselsH2DescentCochainScratch

open groupCohomology CasselsH2DescentCochainScratch

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace CasselsH2MixedGaugeScratch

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

#print axioms exists_mixed_zero_representative

end CasselsH2MixedGaugeScratch
