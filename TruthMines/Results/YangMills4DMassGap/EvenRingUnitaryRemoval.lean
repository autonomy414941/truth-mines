module

public import TruthMines.Results.YangMills4DMassGap.EvenRingReflection
public import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic

/-! # Removal of both families of commuting local unitary phases

Choose an absolute-trace maximizing finite even word with the fewest
nonneutral sites. The balanced reflection cut leaves both scores maximal,
but strictly reduces the marked count on at least one reflected ring.
This eliminates the first family; cyclicity eliminates the second.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.EvenRing

open Matrix
open TruthMines.Core.LinearAlgebra
open scoped Matrix MatrixOrder ComplexOrder BigOperators

variable {I X Y :Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y]

/-- Stage A with actual finite complex matrices and adjoint-closed label
families. No sign premise is imposed on any mixed trace. -/
theorem exists_neutral_site_word (A:Mat I) (hA:A.PosSemidef)
    (U:X→Matrix.unitaryGroup I ℂ) (G:Y→Mat I) (x0:X) (sx:X→X) (sy:Y→Y)
    (hx0:(U x0:Mat I)=1) (hx:∀x,(U (sx x):Mat I)=(U x:Mat I)ᴴ)
    (hxfix:∀x,sx x=x0↔x=x0) (hy:∀y,G (sy y)=(G y)ᴴ)
    (hcomm:∀x,Commute A (U x:Mat I))
    {h:ℕ} (hh:0<h) (l:List (X×Y)) (hl:l.length=2*h) :
    let F:=fun x=>A*(U x:Mat I)
    ∃ k:List (X×Y),k.length=2*h ∧ (∀p∈k,p.1=x0) ∧
      ‖(wordVal F G l).trace‖≤‖(wordVal F G k).trace‖ := by
  classical
  dsimp only
  let F:=fun x:X=>A*(U x:Mat I)
  let V:=List.Vector (X×Y) (2*h)
  let score (v:V):ℝ:=‖(wordVal F G v.val).trace‖
  let v₀:V:=⟨l,hl⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image (Finset.univ:Finset V) score
    ⟨v₀,Finset.mem_univ _⟩
  let sel:Finset V:=Finset.univ.filter fun w=>score w=score v
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image sel
    (fun w=>w.val.countP (mark x0)) ⟨v,by simp [sel]⟩
  have hueq : score u=score v := (Finset.mem_filter.mp hu).2
  have hmax (w:V) : score w≤score u := by rw [hueq]; exact hv w (Finset.mem_univ _)
  by_cases hz:score u=0
  · let y:Y:=Classical.choice ‹Nonempty Y›
    refine ⟨List.replicate (2*h) (x0,y),by simp,?_,?_⟩
    · intro p hp; simpa using congrArg Prod.fst (List.eq_of_mem_replicate hp)
    · exact (hmax v₀).trans (hz ▸ norm_nonneg _)
  have hpos:0<score u:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hcount:u.val.countP (mark x0)=0 := by
    by_contra hc
    obtain ⟨j,p,a,q,b,he,ha,hb,hle₁,hle₂,hlt⟩ :=
      exists_balanced_diameter (mark x0) u.val hh u.property (Nat.pos_of_ne_zero hc)
    let P:V:=⟨reflectedWord sx sy x0 p.2 a,by rw [reflectedWord_length,ha]⟩
    let Q:V:=⟨reflectedWord sx sy x0 q.2 b,by rw [reflectedWord_length,hb]⟩
    have hcut:score u^2≤score P*score Q := by
      have hc' := reflection_cut_sq A hA U G x0 hx0 sx sy hx hy hcomm p.1 q.1 p.2 q.2 a b
      have ht := wordTrace_rotate F G u.val j
      rw [he] at ht
      change ‖(wordVal F G u.val).trace‖^2≤_
      rw [← ht]
      exact hc'
    have hp₀:0≤score P:=norm_nonneg _
    have hq₀:0≤score Q:=norm_nonneg _
    have hp : score P=score u := by
      by_contra hn
      have hlt':score P<score u:=lt_of_le_of_ne (hmax P) hn
      have hprod:score P*score Q<score u*score u :=
        (mul_le_mul_of_nonneg_left (hmax Q) hp₀).trans_lt
          (mul_lt_mul_of_pos_right hlt' hpos)
      nlinarith
    have hq : score Q=score u := by
      by_contra hn
      have hlt':score Q<score u:=lt_of_le_of_ne (hmax Q) hn
      have hprod:score P*score Q<score u*score u :=
        (mul_le_mul_of_nonneg_right (hmax P) hq₀).trans_lt
          (mul_lt_mul_of_pos_left hlt' hpos)
      nlinarith
    have hpmin := hmin P (by simp [sel,hp,hueq])
    have hqmin := hmin Q (by simp [sel,hq,hueq])
    change u.val.countP (mark x0)≤(reflectedWord sx sy x0 p.2 a).countP (mark x0) at hpmin
    change u.val.countP (mark x0)≤(reflectedWord sx sy x0 q.2 b).countP (mark x0) at hqmin
    rw [reflectedWord_count sx sy x0 hxfix] at hpmin hqmin
    omega
  refine ⟨u.val,u.property,?_,hmax v₀⟩
  intro p hp
  have := List.countP_eq_zero.mp hcount p hp
  simpa [mark] using this

omit [Fintype Y] [Nonempty Y] in
/-- The cyclic shift across a constant site factor is an actual trace
identity, including singular matrices. -/
omit [Fintype Y] [Nonempty Y] in
theorem trace_slide_constant (A:Mat I) (G:Y→Mat I) (l:List Y) :
    ((l.map fun y=>A*G y).prod).trace=((l.map fun y=>G y*A).prod).trace := by
  have slide (k:List Y) : (k.map fun y=>A*G y).prod*A=A*(k.map fun y=>G y*A).prod := by
    induction k with
    | nil => simp
    | cons y k ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [mul_assoc,ih]
      simp [mul_assoc]
  cases l with
  | nil => rfl
  | cons y l =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = (A*(G y*(l.map fun y=>A*G y).prod)).trace := by rw [mul_assoc]
      _ = ((G y*(l.map fun y=>A*G y).prod)*A).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc,slide]; simp [mul_assoc]

/-- The two signs of a unitary phase, and the neutral choice. -/
def phase (U:Matrix.unitaryGroup I ℂ) : Option Bool→Matrix.unitaryGroup I ℂ
  | none=>1
  | some false=>U
  | some true=>U⁻¹

def phaseAdj : Option Bool→Option Bool
  | none=>none
  | some b=>some (!b)

private theorem phase_adj (U:Matrix.unitaryGroup I ℂ) (x:Option Bool) :
    (phase U (phaseAdj x):Mat I)=(phase U x:Mat I)ᴴ := by
  cases x with
  | none=>simp [phase,phaseAdj]
  | some b=>cases b <;> simp [phase,phaseAdj,Matrix.star_eq_conjTranspose]

private theorem phase_fix (x:Option Bool) : phaseAdj x=none↔x=none := by
  cases x <;> simp [phaseAdj]

private theorem phase_commutes (A:Mat I) (U:Matrix.unitaryGroup I ℂ)
    (hc:Commute A (U:Mat I)) (x:Option Bool) :
    Commute A (phase U x:Mat I) := by
  cases x with
  | none=>simp [phase]
  | some b=>
    cases b
    · exact hc
    · change Commute A (↑(U⁻¹):Mat I)
      have h₂:(↑(U⁻¹):Mat I)*(U:Mat I)=1:=by simp
      show A*(↑(U⁻¹):Mat I)=(↑(U⁻¹):Mat I)*A
      calc
        _ = (↑(U⁻¹):Mat I)*((U:Mat I)*A)*(↑(U⁻¹):Mat I) := by rw [← mul_assoc,h₂,one_mul]
        _ = _ := by rw [← hc.eq]; simp [mul_assoc]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem wordVal_neutral (F:X→Mat I) (G:Y→Mat I) (x0:X) (k:List (X×Y))
    (hk:∀p∈k,p.1=x0) :
    wordVal F G k=((k.map fun p=>F x0*G p.2).prod) := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  rw [hk p hp]

/-- Stages A/B of the finite real-valued ring reflection estimate.
The exponent is every positive even period 2h, not merely a power of two.
Both phases can be removed with no commutation across the two factors. -/
theorem even_ring_unitary_removal (A D:Mat I) (hA:A.PosSemidef) (hD:D.PosSemidef)
    (U V:Matrix.unitaryGroup I ℂ) (hU:Commute A (U:Mat I)) (hV:Commute D (V:Mat I))
    {h:ℕ} (hh:0<h) :
    ‖((A*(U:Mat I)*(D*(V:Mat I)))^(2*h)).trace‖ ≤ ‖((A*D)^(2*h)).trace‖ := by
  let F:=fun x:Option Bool=>A*(phase U x:Mat I)
  let G:=fun y:Option Bool=>D*(phase V y:Mat I)
  have hGa:∀y,G (phaseAdj y)=(G y)ᴴ := by
    intro y
    have hc:=phase_commutes D V hV y
    have hDh : Dᴴ=D := hD.isHermitian
    simp only [G,phase_adj,Matrix.conjTranspose_mul,hDh]
    simpa only [Matrix.conjTranspose_mul,hDh] using
      (congrArg Matrix.conjTranspose hc.eq.symm)
  let l:=List.replicate (2*h) (some false,some false)
  obtain ⟨k,hk,hneutral,hfirst⟩:=exists_neutral_site_word A hA (phase U) G none phaseAdj phaseAdj
    (by simp [phase]) (phase_adj U) phase_fix hGa (phase_commutes A U hU) hh l (by simp [l])
  have h₁:‖((A*(U:Mat I)*(D*(V:Mat I)))^(2*h)).trace‖≤‖(wordVal F G k).trace‖ := by
    simpa [F,G,l,wordVal,phase,List.map_replicate,List.prod_replicate] using hfirst
  have hswap : (wordVal F G k).trace=(wordVal G F (k.map Prod.swap)).trace := by
    have hw :wordVal F G k=(k.map fun p=>A*G p.2).prod := by
      simpa [F,phase] using wordVal_neutral F G none k hneutral
    rw [hw]
    have ht := trace_slide_constant A G (k.map Prod.snd)
    have hwm:wordVal G F (k.map Prod.swap)=(k.map fun p=>G p.2*A).prod := by
      unfold wordVal
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      simp [F,phase,hneutral p hp]
    simpa [hwm,List.map_map,Function.comp_def] using ht
  -- The second reflection may vary the first-family links again.  They
  -- instead carry the constant A here, because every first-family site
  -- has already been neutralized.  Use the identical cut with this
  -- constant link map.
  let G₀:Unit→Mat I:=fun _=>A
  let k₀:=k.map fun p=>(p.2,())
  have he₀:(wordVal G F (k.map Prod.swap)).trace=(wordVal G G₀ k₀).trace := by
    unfold wordVal
    rw [List.map_map,List.map_map]
    apply congrArg Matrix.trace
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    simp [G₀,F,phase,hneutral p hp]
  obtain ⟨v,hv,hvn,hvscore⟩:=exists_neutral_site_word D hD (phase V) G₀ none phaseAdj id
    (by simp [phase]) (phase_adj V) phase_fix (fun _=>hA.isHermitian.symm)
    (phase_commutes D V hV) hh k₀ (by simp [k₀,hk])
  have hvword:wordVal G G₀ v=(D*A)^(2*h) := by
    rw [wordVal_neutral G G₀ none v hvn]
    have he : v.map (fun p=>G none*G₀ p.2)=List.replicate (2*h) (D*A) := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp [hv],by intro x hx; exact (by simpa [G,G₀,phase] using hx : ¬v=[] ∧ x=D*A).2⟩
    rw [he,List.prod_replicate]
  have hlast : ((D*A)^(2*h)).trace=((A*D)^(2*h)).trace := by
    simpa [List.map_replicate,List.prod_replicate] using (trace_slide_constant D (fun _ : Unit=>A) (List.replicate (2*h) ()))
  rw [hvword,hlast] at hvscore
  exact h₁.trans ((le_of_eq (congrArg norm (hswap.trans he₀))).trans hvscore)

/-- The positive-factor even trace is literally an HS square in the
native matrix space, even when either factor is singular. -/
theorem even_ring_positive_trace (A D:Mat I) (hA:A.PosSemidef) (hD:D.PosSemidef) (h:ℕ) :
    let B:=CFC.sqrt A
    ((A*D)^(2*h)).trace=(hsNormSq ((B*D*B)^h):ℂ) := by
  dsimp only
  let B:=CFC.sqrt A
  have hBA:B*B=A:=CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hBh:Bᴴ=B:=(CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hDh:Dᴴ=D:=hD.isHermitian
  have hshift : ((A*D)^(2*h)).trace=((B*D*B)^(2*h)).trace := by
    have ht:=trace_slide_constant B (fun _ :Unit=>B*D) (List.replicate (2*h) ())
    simpa only [List.map_replicate,List.prod_replicate,← mul_assoc,hBA] using ht
  let H:=B*D*B
  have hH:Hᴴ=H:=by simp [H,Matrix.conjTranspose_mul,hBh,hDh,mul_assoc]
  have hpow:(H^h)ᴴ=H^h:=by rw [Matrix.conjTranspose_pow,hH]
  change ((A*D)^(2*h)).trace=(hsNormSq (H^h):ℂ)
  rw [hshift]
  change (H^(2*h)).trace=_
  calc
    _ = (H^h * (H^h)ᴴ).trace := by rw [hpow,← pow_two,← pow_mul]; congr 2; omega
    _ = _ := by rw [Matrix.trace_mul_comm,← hsInner,hsInner_self_eq_hsNormSq]

/-- The source's actual real comparison after removal of the two
unitary factors. This asserts no Loewner-monotonicity or physical limit. -/
theorem even_ring_unitary_removal_real (A D:Mat I) (hA:A.PosSemidef) (hD:D.PosSemidef)
    (U V:Matrix.unitaryGroup I ℂ) (hU:Commute A (U:Mat I)) (hV:Commute D (V:Mat I))
    {h:ℕ} (hh:0<h) :
    ‖((A*(U:Mat I)*(D*(V:Mat I)))^(2*h)).trace‖ ≤ (((A*D)^(2*h)).trace).re := by
  have hbound:=even_ring_unitary_removal A D hA hD U V hU hV hh
  have htrace:=even_ring_positive_trace A D hA hD h
  dsimp only at htrace
  rw [htrace,Complex.norm_real,Real.norm_of_nonneg (hsNormSq_nonneg _)] at hbound
  rw [htrace,Complex.ofReal_re]
  exact hbound

end TruthMines.Results.YangMills4DMassGap.EvenRing
