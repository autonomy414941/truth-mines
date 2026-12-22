import CasselsH2MixedGaugeScratch

open groupCohomology CasselsH2DescentCochainScratch CasselsH2MixedGaugeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2QuotientFactorScratch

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

#print axioms mixed_zero_quotient_factor
#print axioms relative_H2_kernel_at_cochain

end CasselsH2QuotientFactorScratch
