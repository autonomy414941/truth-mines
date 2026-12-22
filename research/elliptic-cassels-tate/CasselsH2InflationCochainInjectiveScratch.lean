import CasselsH2MixedGaugeScratch

open groupCohomology CasselsH2DescentCochainScratch CasselsH2MixedGaugeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2InflationCochainInjectiveScratch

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

#print axioms descend_coboundary_witness

end CasselsH2InflationCochainInjectiveScratch
