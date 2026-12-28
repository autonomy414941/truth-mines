module

public import TruthMines.Results.FewDistances.ThreeDistance64.TranslatedSitePacking
public import TruthMines.Results.FewDistances.ThreeDistance64.SignedPacking

/-! # The balanced-site packing closes the large top-normalized middle scale -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_mean_le_balanced_site {G I : Finset E} {x : E} {r t : ℝ}
    (hG : G.card=16) (hI : I.card=4) (hIG : I⊆G) (hx : x∈I)
    (hr : ∀ y∈I,x≠y → ‖x-y‖≤r) (ht : ∀ y∈G,‖x-y‖≤t) :
    ‖x-finiteMean G‖≤(12*t+3*r)/16 := by
  classical
  have hne : G.Nonempty := ⟨x,hIG hx⟩
  have hErase : (I.erase x).card=3 := by
    have H := Finset.card_erase_add_one hx
    omega
  have hDiff : (G\I).card=12 := by
    have H := Finset.card_sdiff_add_card_eq_card hIG
    omega
  have h₁ : (∑ y∈I.erase x,‖x-y‖)≤3*r := by
    calc
      _ ≤ ∑ _y∈I.erase x,r := Finset.sum_le_sum fun y hy =>
        hr _ (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm
      _ = _ := by simp [Finset.sum_const,hErase]
  have h₂ : (∑ y∈G\I,‖x-y‖)≤12*t := by
    calc
      _ ≤ ∑ _y∈G\I,t := Finset.sum_le_sum fun y hy => ht _ (Finset.mem_sdiff.mp hy).1
      _ = _ := by simp [Finset.sum_const,hDiff]
  have h₃ := Finset.sum_erase_add I (fun y => ‖x-y‖) hx
  rw [sub_self,norm_zero,add_zero] at h₃
  have h₄ := Finset.sum_sdiff hIG (f := fun y => ‖x-y‖)
  have hsum : (∑ y∈G,‖x-y‖)≤12*t+3*r := by
    rw [← h₄,← h₃]
    exact add_le_add h₂ h₁
  have H := (norm_sub_finiteMean_le hne x).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [hG] at H
  convert H using 1 <;> norm_num <;> ring

private theorem finiteMean_singleton (x : E) : finiteMean {x}=x := by
  simp [finiteMean]

/-- A site index carries its outer group in the first coordinate and
its actual finite site in the second. The unique singleton case uses
the same formula for the translated center as all balanced sites. -/
structure UnitSitePacking (S : Finset E) (Q : Finset (Finset E × Finset E)) (r t : ℝ) : Prop where
  fine_pos : 0<r
  fine_le_middle : r≤t
  middle_le_one : t≤1
  site_sub : ∀ q∈Q,q.2⊆q.1
  group_sub : ∀ q∈Q,q.1⊆S
  profile : ∀ q∈Q,(q.1.card=1 ∧ q.2=q.1) ∨ (q.1.card=16 ∧ q.2.card=4)
  fine : ∀ q∈Q,∀ x∈q.2,∀ y∈q.2,x≠y → ‖x-y‖=r
  medium : ∀ q∈Q,∀ q'∈Q,q≠q' → q.1=q'.1 → ∀ x∈q.2,∀ y∈q'.2,‖x-y‖=t
  max_dist : ∀ q∈Q,∀ q'∈Q,q.1≠q'.1 → ∀ x∈q.2,∀ y∈q'.2,‖x-y‖=1
  group_diam : ∀ q∈Q,∀ x∈q.1,∀ y∈q.1,‖x-y‖≤t
  diam : ∀ x∈S,∀ y∈S,‖x-y‖≤1
  cover_card : (∑ q∈Q,q.2.card)=S.card

theorem UnitSitePacking.card_le64_of_large_middle [FiniteDimensional ℝ E]
    {S : Finset E} {Q : Finset (Finset E × Finset E)} {r t : ℝ}
    (P : UnitSitePacking S Q r t) (hdim : Module.finrank ℝ E=3) (ht : 1/3≤t) :
    S.card≤64 := by
  classical
  let e : (Fin 3 → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℝ).trans hdim.symm)
  let ι := Finset E × Finset E
  let d (x : E) := e.symm (r⁻¹ • x)
  let H (i : ι) := i.2.image d
  let ρ := r/t
  let a := (1+ρ)/2
  let b := (1-ρ)/2
  let τ (i : ι) := e.symm (-((1-t)/t) • finiteMean i.1)
  have hr := P.fine_pos
  have htp : 0<t := hr.trans_le P.fine_le_middle
  have hρ : 0≤ρ ∧ ρ≤1 :=
    ⟨div_nonneg hr.le htp.le,(div_le_one htp).mpr P.fine_le_middle⟩
  have hid : Function.Injective d := by
    intro x y hh
    have H := congrArg (fun u : E => r • u) (e.symm.injective hh)
    simpa only [smul_smul,mul_inv_cancel₀ hr.ne',one_smul] using H
  have hHc (i : ι) : (H i).card=i.2.card := Finset.card_image_of_injective _ hid
  have hT (i : ι) (x y : E) :
      e (τ i+a • d x-b • d y)=twoScaleCenter i.1 r t x y := by
    rw [twoScaleCenter_eq_signed_plus_group_shift i.1 hr.ne' htp.ne']
    simp only [τ,d,map_sub,map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply,signedCenter]
    unfold a b
    module
  have hRep (q : ι) (p : Fin 3 → ℝ)
      (hp : p∈signedCloud (τ q) a b (↑(H q) : Set (Fin 3 → ℝ))) :
      ∃ x∈q.2,∃ y∈q.2,e p=twoScaleCenter q.1 r t x y := by
    rcases hp with ⟨z,hZ,rfl⟩
    rcases hZ with ⟨X,hX,V,⟨Y,hY,rfl⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show X∈H q from hX)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show Y∈H q from hY)
    refine ⟨x,hx,y,hy,?_⟩
    simpa only [smul_neg,← sub_eq_add_neg,add_sub_assoc] using hT q x y
  have hDis (q : ι) (hq : q∈Q) (x : E) (hx : x∈q.2) (y : E) (hy : y∈q.2) :
      ‖twoScaleCenter q.1 r t x y-x‖≤1 := by
    rcases P.profile q hq with ⟨hG,hI⟩|⟨hG,hI⟩
    · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hG
      rw [hI,hz] at hx hy
      simp only [Finset.mem_singleton] at hx hy
      subst x y
      rw [hz,twoScaleCenter,finiteMean_singleton,sub_self,smul_zero,smul_zero,add_zero,add_zero,sub_self,norm_zero]
      norm_num
    · exact twoScaleCenter_displacement_le_one hr P.fine_le_middle P.middle_le_one ht
        (norm_sub_mean_le_balanced_site hG hI (P.site_sub q hq) hx
          (fun y hy hxy => (P.fine q hq _ hx y hy hxy).le)
          (fun y hy => P.group_diam q hq _ (P.site_sub q hq hx) y hy))
        (by
          by_cases hh : x=y
          · rw [hh,sub_self,norm_zero]
            exact hr.le
          · exact (P.fine q hq x hx y hy hh).le)
  have hPack := signed_packing_card_le (e := e) Q H (fun _ => a) (fun _ => b) τ
    (L := 3) (by norm_num) (fun _ _ => by unfold a; linarith only [hρ.1])
    (fun _ _ => by unfold b; linarith only [hρ.2]) (fun _ _ => by unfold a b; ring) ?_ ?_ ?_
  · simp only [hHc,P.cover_card] at hPack
    exact_mod_cast (show (S.card:ℝ)≤(64:ℝ) from by norm_num at hPack ⊢; exact hPack)
  · intro q hq X hX Y hY hXY
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
    have hn := P.fine q hq x hx y hy (fun he => hXY (congrArg d he))
    simp only [d,map_sub,ContinuousLinearEquiv.apply_symm_apply,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le),hn,inv_mul_cancel₀ hr.ne',le_refl]
  · intro q hq p hp hqp X hX Y hY
    obtain ⟨x,hx,y,hy,hE⟩ := hRep q X hX
    obtain ⟨u,hu,v,hv,hF⟩ := hRep p Y hY
    rw [map_sub,hE,hF]
    by_cases h : q.1=p.1
    · rw [← h]
      exact twoScaleCenter_same_group_separated q.1 hr P.fine_le_middle
        (P.medium q hq p hp hqp h x hx u hu) (P.medium q hq p hp hqp h y hy u hu)
        (P.medium q hq p hp hqp h x hx v hv)
    · exact twoScaleCenter_cross_group_separated
        ⟨x,P.site_sub q hq hx⟩ ⟨u,P.site_sub p hp hu⟩
        (fun _ hX' => P.group_sub q hq hX') (fun _ hY' => P.group_sub p hp hY') P.diam hr
        P.fine_le_middle P.middle_le_one (P.site_sub q hq hx) (P.site_sub q hq hy)
        (P.site_sub p hp hu) (P.site_sub p hp hv) (P.max_dist q hq p hp h x hx u hu)
  · intro q hq p hp X hX Y hY
    obtain ⟨x,hx,y,hy,hE⟩ := hRep q X hX
    obtain ⟨u,hu,v,hv,hF⟩ := hRep p Y hY
    rw [map_sub,hE,hF]
    have hD := P.diam x (P.group_sub q hq (P.site_sub q hq hx)) u (P.group_sub p hp (P.site_sub p hp hu))
    have h₁ := hDis q hq x hx y hy
    have h₂ := hDis p hp u hu v hv
    let X' := twoScaleCenter q.1 r t x y
    let Y' := twoScaleCenter p.1 r t u v
    have hR : X'-Y'=(X'-x)+(x-u)+(u-Y') := by abel
    change ‖X'-Y'‖≤_
    rw [hR]
    have hA := norm_add_le (X'-x) (x-u)
    have hB := norm_add_le ((X'-x)+(x-u)) (u-Y')
    rw [norm_sub_rev u Y'] at hB
    change ‖X'-x‖≤1 at h₁
    change ‖Y'-u‖≤1 at h₂
    linarith only [hA,hB,h₁,h₂,hD]

end TruthMines.FewDistances.ThreeDistance64
