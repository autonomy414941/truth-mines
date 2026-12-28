module

public import TruthMines.Results.FewDistances.ThreeDistance64.CentralSupportPatch
public import TruthMines.Results.FewDistances.ThreeDistance64.HexAxialProjection

/-! # Central support gives one monotone convex chain of exterior marks -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

private theorem planar_eq_smul_of_area_zero {u v : ℝ × ℝ} (hu : u≠0)
    (h : projectedArea u v=0) : ∃ t : ℝ,v=t • u := by
  have hA : u.1*v.2=u.2*v.1 := sub_eq_zero.mp h
  by_cases h1 : u.1=0
  · have h2 : u.2≠0 := fun h2 => hu (Prod.ext h1 h2)
    have hv : v.1=0 := by
      rw [h1,zero_mul] at hA
      exact (mul_eq_zero.mp hA.symm).resolve_left h2
    refine ⟨v.2/u.2,Prod.ext ?_ ?_⟩
    · change v.1=(v.2/u.2)*u.1
      rw [h1,hv,mul_zero]
    · exact (div_mul_cancel₀ _ h2).symm
  · refine ⟨v.1/u.1,Prod.ext ?_ ?_⟩
    · exact (div_mul_cancel₀ _ h1).symm
    · change v.2=(v.1/u.1)*u.2
      field_simp [h1]
      linarith only [hA]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β r : ℝ} {lam : Fin 3 → ℝ}

theorem AxialChart.eval_hexProjection_of_killing_axis (C : AxialChart P U D)
    (f : StrongDual ℝ E) (hf : f (U-D)=0) (x : E) :
    f x=(f (P 1-P 2)/2)*(C.hexProjected (fun _ => 0) x).1+
      (f (P 0-P 2)-f (P 1-P 2)/2)*(C.hexProjected (fun _ => 0) x).2 := by
  rw [C.eval_of_killing_axis f hf,C.hexProjected_center]
  have H := C.horizontal_sum x
  rw [Fin.sum_univ_three] at H
  have H' := congrArg (fun a : ℝ => a*f (P 1-P 2)) H
  change C.horizontal 0 x*f (P 0-P 2)+C.horizontal 1 x*f (P 1-P 2)=
    (f (P 1-P 2)/2)*(C.horizontal 1 x-C.horizontal 2 x)+
      (f (P 0-P 2)-f (P 1-P 2)/2)*C.horizontal 0 x
  linarith only [H']

/-- The common positive side of the central supports supplies an
injective abscissa and positive orientation for every increasing
triple of exterior marks. All forward chords are in the same open
half-turn. -/
theorem ExteriorPatch.exists_hex_half_chain
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (hR : 3*(r/2)<R) (hr : 0≤r) (hUD : ‖U-D‖=r) (hn : T.Nonempty) :
    ∃ W : E, C.hexProjected (fun _ => 0) W≠0 ∧
      let K (x : E) := projectedArea (C.hexProjected (fun _ => 0) W) (C.hexProjected (fun _ => 0) x)
      Set.InjOn K (T : Set E) ∧
      ∀ a∈T,∀ b∈T,∀ c∈T,K a<K b → K b<K c →
      0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (c-a)) := by
  obtain ⟨f,W,_,hf⟩ := F.exists_common_central_support_direction C hR hr hUD hn
  let p := C.hexProjected (fun _ => 0)
  let K (x : E) := projectedArea (p W) (p x)
  have hEval (x : E) (hx : x∈T) (y : E) :=
    C.eval_hexProjection_of_killing_axis (f x) (hf x hx).2.1 y
  have hW : p W≠0 := by
    intro he
    obtain ⟨y,hy⟩ := hn
    have h := hEval y hy W
    change f y W=(f y (P 1-P 2)/2)*(p W).1+(f y (P 0-P 2)-f y (P 1-P 2)/2)*(p W).2 at h
    rw [he,Prod.fst_zero,Prod.snd_zero,mul_zero,mul_zero,add_zero] at h
    linarith only [h,(hf y hy).2.2.2.2]
  have hγ : ∑ _i : Fin 3,(0:ℝ)=0 := by simp
  have hU (i : Fin 3) : 0<lam i-α*0 := by simpa only [mul_zero,sub_zero] using B.base_pos i
  have hD (i : Fin 3) : 0<lam i+β*0 := by simpa only [mul_zero,add_zero] using B.base_pos i
  have hpI : Set.InjOn p (T : Set E) := fun a ha b hb he =>
    F.injectiveOn_projection B C (fun _ => 0) hγ hU hD ha hb (hexAxesMap_injective he)
  have pScalar (x : E) (hx : x∈T) (y : E) (k : ℝ) (he : p y=k • p W) :
      f x y=k*f x W := by
    have hx1 := hEval x hx y
    have hx2 := hEval x hx W
    change f x y=(f x (P 1-P 2)/2)*(p y).1+(f x (P 0-P 2)-f x (P 1-P 2)/2)*(p y).2 at hx1
    change f x W=(f x (P 1-P 2)/2)*(p W).1+(f x (P 0-P 2)-f x (P 1-P 2)/2)*(p W).2 at hx2
    rw [hx1,hx2,he]
    change (f x (P 1-P 2)/2)*(k*(p W).1)+(f x (P 0-P 2)-f x (P 1-P 2)/2)*(k*(p W).2)=_
    ring
  have hNonCol {a b c : E} (ha : a∈T) (hb : b∈T) (hc : c∈T)
      (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
      projectedArea (p (b-a)) (p (c-a))≠0 := by
    have h := F.projected_area_ne_zero B C (fun _ => 0) hγ hU hD ha hb hc hab hbc hca
    change projectedArea (hexAxesMap _) (hexAxesMap _)≠0
    rw [projectedArea_hexAxesMap]
    exact mul_ne_zero (by norm_num) h
  refine ⟨W,hW,?_,?_⟩
  · intro x hx y hy he
    have hA : projectedArea (p W) (p (x-y))=0 := by
      rw [map_sub,projectedArea_sub_right]
      exact sub_eq_zero.mpr he
    obtain ⟨k,hk⟩ := planar_eq_smul_of_area_zero hW hA
    have hx' := pScalar x hx (x-y) k hk
    have hy' := pScalar y hy (x-y) k hk
    rw [map_sub] at hx' hy'
    have hx0 : 0≤k*f x W := by rw [← hx']; exact sub_nonneg.mpr ((hf x hx).2.2.1 y (F.target_mem y hy))
    have hy0 : k*f y W≤0 := by rw [← hy']; exact sub_nonpos.mpr ((hf y hy).2.2.1 x (F.target_mem x hx))
    have hk0 : k=0 := le_antisymm (nonpos_of_mul_nonpos_left hy0 (hf y hy).2.2.2.2)
      (nonneg_of_mul_nonneg_left hx0 (hf x hx).2.2.2.2)
    rw [hk0,zero_smul,map_sub] at hk
    exact hpI hx hy (sub_eq_zero.mp hk)
  · intro a ha b hb c hc hab hbc
    change K a<K b at hab
    change K b<K c at hbc
    let t := (K b-K a)/(K c-K a)
    have h0 : 0<t := div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
    have h1 : t<1 := (div_lt_one (sub_pos.mpr (hab.trans hbc))).mpr (by linarith only [hbc])
    have ht : t*(K c-K a)=K b-K a := div_mul_cancel₀ _ (sub_ne_zero.mpr (hab.trans hbc).ne')
    let u := (b-a)-t • (c-a)
    have hu : projectedArea (p W) (p u)=0 := by
      change projectedArea (p W) (p ((b-a)-t • (c-a)))=0
      rw [map_sub,map_smul,map_sub,map_sub,projectedArea_sub_right,projectedArea_sub_right]
      have hS : projectedArea (p W) (t • (p c-p a))=t*(K c-K a) := by
        unfold K projectedArea
        change (p W).1*(t*((p c).2-(p a).2))-(p W).2*(t*((p c).1-(p a).1))=_
        ring
      rw [hS,ht]
      change (K b-K a)-(K b-K a)=0
      exact sub_self _
    obtain ⟨k,hk⟩ := planar_eq_smul_of_area_zero hW hu
    have hbF := pScalar b hb u k hk
    have hbN : 0≤f b u := by
      change 0≤f b ((b-a)-t • (c-a))
      rw [map_sub,map_smul,map_sub,map_sub,smul_eq_mul]
      have h₁ := mul_nonneg (sub_nonneg.mpr h1.le)
        (sub_nonneg.mpr ((hf b hb).2.2.1 a (F.target_mem a ha)))
      have h₂ := mul_nonneg h0.le (sub_nonneg.mpr ((hf b hb).2.2.1 c (F.target_mem c hc)))
      linarith only [h₁,h₂]
    have hk0 : 0≤k := nonneg_of_mul_nonneg_left (hbF ▸ hbN) (hf b hb).2.2.2.2
    have hkp : p (b-a)=k • p W+t • p (c-a) := by
      change p ((b-a)-t • (c-a))=_ at hk
      rw [map_sub,map_smul] at hk
      exact eq_add_of_sub_eq hk
    have hA : projectedArea (p (b-a)) (p (c-a))=k*(K c-K a) := by
      rw [hkp,map_sub p c a]
      unfold K projectedArea
      change (k*(p W).1+t*((p c).1-(p a).1))*((p c).2-(p a).2)-
        (k*(p W).2+t*((p c).2-(p a).2))*((p c).1-(p a).1)=_
      ring
    have hneq {x y : E} (h : K x<K y) : x≠y := fun he => h.ne (congrArg K he)
    exact lt_of_le_of_ne (hA.symm ▸ mul_nonneg hk0 (sub_nonneg.mpr (hab.trans hbc).le))
      (hNonCol ha hb hc (hneq hab) (hneq hbc) (hneq (hab.trans hbc)).symm).symm

end TruthMines.FewDistances.ThreeDistance64
