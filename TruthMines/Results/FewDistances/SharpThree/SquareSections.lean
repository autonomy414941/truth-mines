module

public import TruthMines.Results.FewDistances.LargeRatio.SixGeometry

/-!
# A short equilateral square traps every external class in a common parallel plane.
-/

@[expose] public section

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.LargeRatio.SWSixGeometry

def sg (s : Bool) : ℝ := if s then 1 else -1

theorem cannot_expand_square_at_inner_height
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (x y z X Y Z r R : ℝ)
    (rpos : 0<r) (Rbig : r<R) (zpos : 0<z) (Zbig : z<Z)
    (small : ∀ s t : Bool, ‖(x+r*sg s) • u+(y+r*sg t) • v+z • w‖=1)
    (large : ∀ s t : Bool, ‖(X+R*sg s) • u+(Y+R*sg t) • v+z • w‖≤1)
    (higher : ∃ a b : ℝ, ‖a • u+b • v+Z • w‖≤1) : False := by
  let s : Bool := decide (x≤X)
  let t : Bool := decide (y≤Y)
  let U := (x+r*sg s) • u+(y+r*sg t) • v+z • w
  obtain ⟨f,fn,fU⟩ := exists_dual_vector'' ℝ U
  have fu : f U=1 := fU.trans (small s t)
  have fc (p : E) (hp : ‖p‖≤1) : f p≤1 := by
    have h := f.le_opNorm p
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_right fn (norm_nonneg p)).trans
      (by simpa only [one_mul] using hp)))
  have su : (sg s)*f u≥0 := by
    have a := fc ((x+r*sg (!s)) • u+(y+r*sg t) • v+z • w) (small (!s) t).le
    dsimp [U] at fu
    simp only [map_add,map_smul,smul_eq_mul] at fu a
    cases H : s <;> simp [sg,H] at fu a ⊢ <;> nlinarith
  have sv : (sg t)*f v≥0 := by
    have a := fc ((x+r*sg s) • u+(y+r*sg (!t)) • v+z • w) (small s (!t)).le
    dsimp [U] at fu
    simp only [map_add,map_smul,smul_eq_mul] at fu a
    cases H : t <;> simp [sg,H] at fu a ⊢ <;> nlinarith
  have dx : 0≤(X-x)*f u := by
    by_cases H : x≤X
    · have S : s=true := by simp [s,H]
      rw [S] at su
      simp [sg] at su
      exact mul_nonneg (sub_nonneg.mpr H) su
    · have S : s=false := by simp [s,H]
      rw [S] at su
      simp [sg] at su
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge H)) su
  have dy : 0≤(Y-y)*f v := by
    by_cases H : y≤Y
    · have T : t=true := by simp [t,H]
      rw [T] at sv
      simp [sg] at sv
      exact mul_nonneg (sub_nonneg.mpr H) sv
    · have T : t=false := by simp [t,H]
      rw [T] at sv
      simp [sg] at sv
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge H)) sv
  have F := fc ((X+R*sg s) • u+(Y+R*sg t) • v+z • w) (large s t)
  dsimp [U] at fu
  simp only [map_add,map_smul,smul_eq_mul] at fu F
  have uu : sg s * f u=0 := by
    by_contra hn
    have h : 0<(R-r)*(sg s*f u) := mul_pos (sub_pos.mpr Rbig) (lt_of_le_of_ne su (Ne.symm hn))
    nlinarith [mul_nonneg (sub_nonneg.mpr Rbig.le) sv]
  have vv : sg t * f v=0 := by
    by_contra hn
    have h : 0<(R-r)*(sg t*f v) := mul_pos (sub_pos.mpr Rbig) (lt_of_le_of_ne sv (Ne.symm hn))
    nlinarith [mul_nonneg (sub_nonneg.mpr Rbig.le) su]
  have u0 : f u=0 := by
    rcases mul_eq_zero.mp uu with h|h
    · cases H : s <;> norm_num [sg,H] at h
    · exact h
  have v0 : f v=0 := by
    rcases mul_eq_zero.mp vv with h|h
    · cases H : t <;> norm_num [sg,H] at h
    · exact h
  obtain ⟨a,b,H⟩ := higher
  have H := fc (a • u+b • v+Z • w) H
  simp [u0,v0] at H fu
  have pw : 0<f w := by
    by_contra! pw
    nlinarith [mul_nonpos_of_nonneg_of_nonpos zpos.le pw]
  nlinarith [mul_pos (sub_pos.mpr Zbig) pw]

def at3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u v w : E) (x y z : ℝ) : E := x • u+y • v+z • w

def SquareAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (r x y z : ℝ) : Prop :=
  ∀ s t : Bool, ‖at3 u v w (x+r*sg s) (y+r*sg t) z‖=1

theorem square_flip_height
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (r x y z : ℝ) (h : SquareAt u v w r x y z) :
    SquareAt u v (-w) r x y (-z) := by
  intro s t
  simpa [at3] using h s t

private theorem interpolate_corners
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (r X Y Z : ℝ)
    (base : ∀ s t : Bool, ‖at3 u v w (sg s) (sg t) 0‖≤1)
    (high : ∀ s t : Bool, ‖at3 u v w (X+r*sg s) (Y+r*sg t) Z‖≤1)
    (q : ℝ) (q0 : 0≤q) (q1 : q≤1) :
    ∀ s t : Bool, ‖at3 u v w
      (q*X+(1-q+q*r)*sg s) (q*Y+(1-q+q*r)*sg t) (q*Z)‖≤1 := by
  intro s t
  have eq : at3 u v w
      (q*X+(1-q+q*r)*sg s) (q*Y+(1-q+q*r)*sg t) (q*Z) =
      (1-q) • at3 u v w (sg s) (sg t) 0 +
      q • at3 u v w (X+r*sg s) (Y+r*sg t) Z := by
    unfold at3
    module
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr q1),Real.norm_of_nonneg q0]
  have b := mul_le_mul_of_nonneg_left (base s t) (sub_nonneg.mpr q1)
  have h := mul_le_mul_of_nonneg_left (high s t) q0
  linarith

theorem square_heights_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (r x y z X Y Z : ℝ) (rp : 0<r) (rs : r<1/2)
    (uv : ∀ a b : ℝ, ‖a • u+b • v‖=max |a| |b|)
    (h : SquareAt u v w r x y z) (H : SquareAt u v w r X Y Z)
    (dist : ‖at3 u v w (x-X) (y-Y) (z-Z)‖≤1) : z=Z := by
  have base (W : E) (s t : Bool) : ‖at3 u v W (sg s) (sg t) 0‖≤1 := by
    dsimp [at3]
    simp only [zero_smul,add_zero,uv]
    cases s <;> cases t <;> norm_num [sg]
  have nz (X Y Z : ℝ) (H : SquareAt u v w r X Y Z) : Z≠0 := by
    intro zz
    have arr (s t : Bool) : max |X/(2*r)-((if s then 1 else 0)-1/2)|
        |Y/(2*r)-((if t then 1 else 0)-1/2)| = 1/(2*r) := by
      have h0 := H (!s) (!t)
      rw [zz] at h0
      simp only [at3,zero_smul,add_zero,uv] at h0
      have dr : 0<2*r := by positivity
      have F : X/(2*r)-((if s then 1 else 0)-1/2) = (X+r*sg (!s))/(2*r) := by
        cases s <;> simp [sg] <;> field_simp <;> ring
      have G : Y/(2*r)-((if t then 1 else 0)-1/2) = (Y+r*sg (!t))/(2*r) := by
        cases t <;> simp [sg] <;> field_simp <;> ring
      rw [F,G,abs_div,abs_div,abs_of_pos dr,max_div_div_right dr.le,h0]
    apply no_equidistant_point_far_from_four_square_corners (X/(2*r)+1/2) (Y/(2*r)+1/2) (1/(2*r))
    · apply (lt_div_iff₀ (by positivity : 0<2*r)).2
      linarith
    · intro s t
      convert arr s t using 2 <;> ring
  have poscomp (W : E) (x y z X Y Z : ℝ)
      (Hz : 0<z) (HZ : z<Z)
      (lo : SquareAt u v W r x y z) (hi : SquareAt u v W r X Y Z) : False := by
    have Zpos : 0<Z := Hz.trans HZ
    let q := z/Z
    have qp : 0≤q := div_nonneg Hz.le Zpos.le
    have q1 : q<1 := (div_lt_one Zpos).2 HZ
    have ze : q*Z=z := div_mul_cancel₀ _ Zpos.ne'
    have big : r<1-q+q*r := by nlinarith [mul_pos (sub_pos.mpr q1) (show 0<1-r by linarith)]
    have L := interpolate_corners u v W r X Y Z (base W) (fun s t=>(hi s t).le) q qp q1.le
    rw [ze] at L
    exact cannot_expand_square_at_inner_height u v W x y z (q*X) (q*Y) Z r _
      rp big Hz HZ lo L ⟨X+r*sg false,Y+r*sg false,(hi false false).le⟩
  have opp (W : E) (x y z X Y Z : ℝ)
      (Hz : 0<z) (HZ : Z<0) (near : z≤ -Z)
      (lo : SquareAt u v W r x y z)
      (D : ‖at3 u v W (x-X) (y-Y) (z-Z)‖≤1) : False := by
    have zp : 0<z-Z := by linarith
    let q := z/(z-Z)
    have qp : 0≤q := div_nonneg Hz.le zp.le
    have q1 : q≤1/2 := (div_le_iff₀ zp).2 (by linarith)
    have ze : q*(z-Z)=z := div_mul_cancel₀ _ zp.ne'
    have H0 (s t : Bool) : ‖at3 u v W (x-X+0*sg s) (y-Y+0*sg t) (z-Z)‖≤1 := by simpa using D
    have L := interpolate_corners u v W 0 (x-X) (y-Y) (z-Z) (base W) H0 q qp (by linarith)
    simp only [mul_zero,add_zero,ze] at L
    exact cannot_expand_square_at_inner_height u v W x y z (q*(x-X)) (q*(y-Y)) (z-Z) r _
      rp (by linarith) Hz (by linarith) lo L ⟨x-X,y-Y,D⟩
  have swapD : ‖at3 u v w (X-x) (Y-y) (Z-z)‖≤1 := by
    have eq : at3 u v w (X-x) (Y-y) (Z-z)= -at3 u v w (x-X) (y-Y) (z-Z) := by unfold at3; module
    simpa [eq] using dist
  rcases lt_or_gt_of_ne (nz x y z h) with zn|zp
  · rcases lt_or_gt_of_ne (nz X Y Z H) with Zn|Zp
    · rcases lt_trichotomy z Z with lt|eq|gt
      · exact (poscomp (-w) X Y (-Z) x y (-z) (by linarith) (by linarith)
          (square_flip_height _ _ _ _ _ _ _ H) (square_flip_height _ _ _ _ _ _ _ h)).elim
      · exact eq
      · exact (poscomp (-w) x y (-z) X Y (-Z) (by linarith) (by linarith)
          (square_flip_height _ _ _ _ _ _ _ h) (square_flip_height _ _ _ _ _ _ _ H)).elim
    · by_cases near : Z≤ -z
      · exact (opp w X Y Z x y z Zp zn near H swapD).elim
      · apply False.elim
        apply opp (-w) x y (-z) X Y (-Z) (by linarith) (by linarith) (by linarith)
          (square_flip_height _ _ _ _ _ _ _ h)
        unfold at3 at dist ⊢; convert dist using 2; module
  · rcases lt_or_gt_of_ne (nz X Y Z H) with Zn|Zp
    · by_cases near : z≤ -Z
      · exact (opp w x y z X Y Z zp Zn near h dist).elim
      · apply False.elim
        apply opp (-w) X Y (-Z) x y (-z) (by linarith) (by linarith) (by linarith)
          (square_flip_height _ _ _ _ _ _ _ H)
        unfold at3 at swapD ⊢; convert swapD using 2; module
    · rcases lt_trichotomy z Z with lt|eq|gt
      · exact (poscomp w x y z X Y Z zp lt h H).elim
      · exact eq
      · exact (poscomp w X Y Z x y z Zp gt H h).elim



theorem planar_short_square_excludes_large_external_class
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (g : E→ₗ[ℝ] ℝ) (gne : g≠0)
    (A : Fin 4→E) (Y : Fin 5→E) (c r : ℝ) (rp : 0<r) (rs : r<1/2)
    (Aheight : ∀ i,g (A i)=c)
    (As : ∀ i j,i≠j→‖A i-A j‖=r)
    (Ys : ∀ i j,i≠j→‖Y i-Y j‖=r)
    (long : ∀ i j,‖Y i-A j‖=1) : False := by
  classical
  let W := g.ker
  have Wdim : Module.finrank ℝ W≤2 := by
    have H := g.finrank_range_add_finrank_ker
    have nz : g.range ≠ ⊥ := by
      intro h
      exact gne (LinearMap.range_eq_bot.mp h)
    have rank := (Submodule.one_le_finrank_iff).2 nz
    change Module.finrank ℝ g.ker≤2
    omega
  let B (i : Fin 4) : W := ⟨r⁻¹ • (A i-A 0),by
    change g (r⁻¹ • (A i-A 0))=0
    simp [Aheight]⟩
  have Bs (i j : Fin 4) (ne : i≠j) : ‖B i-B j‖=1 := by
    change ‖r⁻¹ • (A i-A 0)-r⁻¹ • (A j-A 0)‖=1
    rw [←smul_sub,show (A i-A 0)-(A j-A 0)=A i-A j by abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),As i j ne,inv_mul_cancel₀ rp.ne']
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,eq⟩ :=
    equilateral_four_has_bisecting_diagonals Wdim B Bs
  let U := B k-B i
  let V := B l-B i
  let u : E := U
  let v : E := V
  have hu : ‖U‖=1 := Bs k i hik.symm
  have hv : ‖V‖=1 := Bs l i hil.symm
  have eplus : U+V=B j-B i := by
    dsimp [U,V]
    rw [show B k-B i+(B l-B i)=(B k+B l)-B i-B i by abel,←eq]
    abel
  have eminus : U-V=B k-B l := by dsimp [U,V]; abel
  have hp : ‖U+V‖=1 := by rw [eplus,Bs _ _ hij.symm]
  have hm : ‖U-V‖=1 := by rw [eminus,Bs _ _ hkl]
  have uv (x y : ℝ) : ‖x • u+y • v‖=max |x| |y| :=
    equilateral_square_forces_sup_norm U V hu hv hp hm x y
  have uq : r • u=A k-A i := by
    change r • (r⁻¹ • (A k-A 0)-r⁻¹ • (A i-A 0))=_
    rw [←smul_sub,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    abel
  have vq : r • v=A l-A i := by
    change r • (r⁻¹ • (A l-A 0)-r⁻¹ • (A i-A 0))=_
    rw [←smul_sub,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    abel
  have jp : r • u+r • v=A j-A i := by
    have e : A i+A j=A k+A l := by
      have w := congrArg (fun z : W => r • (z : E)) eq
      change r • (r⁻¹ • (A i-A 0)+r⁻¹ • (A j-A 0))=
        r • (r⁻¹ • (A k-A 0)+r⁻¹ • (A l-A 0)) at w
      simp only [smul_add,smul_smul,mul_inv_cancel₀ rp.ne',one_smul] at w
      linear_combination (norm := module) w
    rw [uq,vq]
    linear_combination (norm := module) -e
  obtain ⟨w,gw⟩ : ∃ w : E,g w=1 := by
    obtain ⟨w,hw⟩ : ∃ q : E,g q≠0 := by
      by_contra! h
      apply gne
      ext a; simpa using h a
    refine ⟨(g w)⁻¹ • w,?_⟩
    simp [hw]
  let o := A i+(r/2) • u+(r/2) • v
  have corners (s t : Bool) : ∃ n, A n=o+(r/2*sg s) • u+(r/2*sg t) • v := by
    cases s <;> cases t
    · refine ⟨i,?_⟩
      dsimp [o,sg]
      module
    · refine ⟨l,?_⟩
      dsimp [o,sg]
      linear_combination (norm := module) -vq
    · refine ⟨k,?_⟩
      dsimp [o,sg]
      linear_combination (norm := module) -uq
    · refine ⟨j,?_⟩
      dsimp [o,sg]
      linear_combination (norm := module) -jp
  let z (p : Fin 5) := g (Y p-o)
  have repr (p : Fin 5) : ∃ x y : ℝ, Y p-o=at3 u v w x y (z p) := by
    have K : Y p-o-(z p) • w∈W := by
      change g (Y p-o-(z p) • w)=0
      simp [z,gw]
    obtain ⟨⟨x,y⟩,hh⟩ := square_spans_two_dimensional_space Wdim hu hv hp hm
      ⟨Y p-o-(z p) • w,K⟩
    refine ⟨x,y,?_⟩
    have e := congrArg Subtype.val hh
    change x • u+y • v=Y p-o-(z p) • w at e
    unfold at3
    rw [e]
    abel
  choose x y R using repr
  have sat (p : Fin 5) : SquareAt u v w (r/2) (x p) (y p) (z p) := by
    intro s t
    obtain ⟨n,N⟩ := corners (!s) (!t)
    have enc : ∀ b : Bool, sg (!b)= -sg b := by intro b; cases b <;> norm_num [sg]
    have hh : Y p-A n = at3 u v w (x p+r/2*sg s) (y p+r/2*sg t) (z p) := by
      rw [N,enc,enc]
      have e := R p
      unfold at3 at e ⊢
      linear_combination (norm := module) e
    rw [←hh,long]
  have same (p q : Fin 5) : z p=z q := by
    apply square_heights_eq u v w (r/2) (x p) (y p) (z p) (x q) (y q) (z q)
      (by linarith) (by linarith) uv (sat p) (sat q)
    have eq : at3 u v w (x p-x q) (y p-y q) (z p-z q)=Y p-Y q := by
      unfold at3
      have e1 := R p
      have e2 := R q
      unfold at3 at e1 e2
      linear_combination (norm := module) e2-e1
    rw [eq]
    by_cases Ne : p=q
    · simp [Ne]
    · rw [Ys p q Ne]
      linarith
  let Y' (p : Fin 5) : W := ⟨Y p-Y 0,by
    change g (Y p-Y 0)=0
    have e := same p 0
    dsimp [z] at e
    rw [g.map_sub,g.map_sub] at e
    rw [g.map_sub]
    linarith⟩
  have Y's (i j : Fin 5) (ne : i≠j) : ‖Y' i-Y' j‖=r := by
    change ‖(Y i-Y 0)-(Y j-Y 0)‖=r
    rw [show (Y i-Y 0)-(Y j-Y 0)=Y i-Y j by abel,Ys i j ne]
  exact (by decide : ¬(Fintype.card (Fin 5)≤4)) (planar_equilateral_card_le_four Wdim Y' r rp Y's)


end TruthMines.FewDistances.FiniteRatio.SWFive
