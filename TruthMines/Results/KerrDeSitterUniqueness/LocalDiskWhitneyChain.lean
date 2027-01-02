/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyOverlap
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry

/-! # True Whitney chains in a planar half-strip

Geometric steps grow the positive height by at most 9/8 to a fixed
middle height. Horizontal steps then run between the two translation
parameters. The scale-independent actual disk mean comparison
therefore costs O(1+|log h|) vertically, and a finite horizontal chain.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem abs_diff_chain (a:ℕ→ℝ){K:ℝ}(N:ℕ)
    (h:∀k<N,|a (k+1)-a k|≤K):
    |a N-a 0|≤(N:ℝ)*K:=by
  induction N with
  | zero => simp
  | succ N ih =>
    have h₁:=ih (fun k hk=>h k (by omega))
    have h₂:=h N (by omega)
    calc
      _=|(a (N+1)-a N)+(a N-a 0)|:=by ring_nf
      _≤|a (N+1)-a N|+|a N-a 0|:=abs_add_le _ _
      _≤_:=by rw [Nat.cast_succ]; linarith

/-- The actual number of geometric steps is logarithmic, with a
possibly shorter last step arriving exactly at H. -/
theorem whitney_vertical_chain (a:ℝ→ℝ){h H K:ℝ}(hh:0<h)(hhH:h≤H)(hK:0≤K)
    (hstep:∀x y,0<x→x≤y→y≤(9/8)*x→y≤H→|a y-a x|≤K):
    |a H-a h|≤K*(Real.log (H/h)/Real.log (9/8)+1):=by
  let q:ℝ:=9/8
  have hq:1<q:=by norm_num [q]
  have hq0:0<q:=by linarith
  have hH:=hh.trans_le hhH
  let L:=Real.log (H/h)/Real.log q
  have hqlog:=Real.log_pos hq
  have hL:0≤L:=div_nonneg (Real.log_nonneg ((le_div_iff₀ hh).2 (by simpa using hhH))) hqlog.le
  let N:=⌈L⌉₊
  let b (k:ℕ):ℝ:=min H (h*q^k)
  have hb₀:b 0=h:=by simp [b,min_eq_right hhH]
  have hbpos (k:ℕ):0<b k:=lt_min hH (mul_pos hh (pow_pos hq0 _))
  have hbH (k:ℕ):b k≤H:=min_le_left _ _
  have hmon (k:ℕ):b k≤b (k+1):=by
    apply min_le_min_left
    rw [pow_succ]
    nlinarith [show 0≤h*q^k by positivity]
  have hratio (k:ℕ):b (k+1)≤q*b k:=by
    by_cases hx:h*q^k≤H
    · rw [show b k=h*q^k from min_eq_right hx]
      exact (min_le_right H (h*q^(k+1))).trans_eq (by rw [pow_succ]; ring)
    · rw [show b k=H from min_eq_left (le_of_not_ge hx)]
      exact (hbH _).trans (by nlinarith)
  have hceil:L≤(N:ℝ):=Nat.le_ceil L
  have hn:(N:ℝ)<L+1:=Nat.ceil_lt_add_one hL
  have hbN:b N=H:=by
    apply min_eq_left
    have hlog:Real.log (H/h)≤(N:ℝ)*Real.log q:=(div_le_iff₀ hqlog).1 hceil
    by_contra! hlt
    have hl:=Real.log_lt_log (mul_pos hh (pow_pos hq0 N)) hlt
    rw [Real.log_mul hh.ne' (pow_ne_zero _ hq0.ne'),Real.log_pow] at hl
    rw [Real.log_div hH.ne' hh.ne'] at hlog
    linarith
  have hchain:=abs_diff_chain (fun k=>a (b k)) N (fun k _=>
    hstep (b k) (b (k+1)) (hbpos k) (hmon k) (hratio k) (hbH _))
  rw [hb₀,hbN] at hchain
  exact hchain.trans (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right hn.le hK)

/-- Equally spaced horizontal steps joining two parameters which
remain in the same genuine half-line. -/
theorem whitney_horizontal_chain (a:ℝ→ℝ){t t₀ T δ K:ℝ}
    (ht:T≤t)(ht₀:T≤t₀)(hδ:0<δ)(hK:0≤K)
    (hstep:∀x y,T≤x→T≤y→|y-x|≤δ→|a y-a x|≤K):
    |a t-a t₀|≤K*(|t-t₀|/δ+2):=by
  let L:=|t-t₀|/δ
  have hL:0≤L:=div_nonneg (abs_nonneg _) hδ.le
  let N:ℕ:=⌈L⌉₊+1
  have hNp:0<(N:ℝ):=by dsimp [N]; positivity
  let b (k:ℕ):ℝ:=t₀+(k:ℝ)/(N:ℝ)*(t-t₀)
  have hb₀:b 0=t₀:=by simp [b]
  have hbN:b N=t:=by simp [b]
  have hb (k:ℕ)(hk:k≤N):T≤b k:=by
    have ha:0≤(k:ℝ)/(N:ℝ):=by positivity
    have hb:(k:ℝ)/(N:ℝ)≤1:=(div_le_iff₀ hNp).2 (by rw [one_mul]; exact_mod_cast hk)
    unfold b
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₀) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ht) ha]
  have hceil:L≤(N:ℝ):=(Nat.le_ceil L).trans (by dsimp [N]; simp)
  have hmesh (k:ℕ):|b (k+1)-b k|≤δ:=by
    rw [show b (k+1)-b k=(t-t₀)/(N:ℝ) by
      unfold b
      rw [Nat.cast_succ]
      field_simp [hNp.ne']; ring]
    rw [abs_div,abs_of_pos hNp]
    apply (div_le_iff₀ hNp).2
    have h:= (div_le_iff₀ hδ).1 hceil
    simpa [mul_comm] using h
  have hchain:=abs_diff_chain (fun k=>a (b k)) N (fun k hk=>
    hstep (b k) (b (k+1)) (hb k hk.le) (hb (k+1) (by omega)) (hmesh k))
  rw [hb₀,hbN] at hchain
  have hn:(N:ℝ)≤L+2:=by
    dsimp [N]
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hL]
  exact hchain.trans (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right hn hK)

/-- The true lower half-strip with an open left edge, and width l. -/
def whitneyStrip (tmin l:ℝ):Set Plane:={z|tmin<z 0 ∧ 0<z 1 ∧ z 1<l}

def whitneyMean (f:Plane→ℝ)(t h:ℝ):ℝ :=
  diskMean f (microscopicEuclidean (t,h)) (h/64)

/-- Select the lower or upper horizontal edge; h is the actual
distance from that edge. -/
def whitneySideHeight (upper:Bool)(l h:ℝ):ℝ:=if upper then l-h else h

def whitneySideMean (f:Plane→ℝ)(upper:Bool)(l t h:ℝ):ℝ:=
  diskMean f (microscopicEuclidean (t,whitneySideHeight upper l h)) (h/64)

private theorem whitney_ball_inside (upper:Bool){tmin l t h:ℝ}(_hl:0<l)(ht:tmin+l≤t)
    (hh:0<h)(hhL:h≤l/4):
    ball (microscopicEuclidean (t,whitneySideHeight upper l h)) h ⊆ whitneyStrip tmin l:=by
  intro z hz
  have hd:‖z-microscopicEuclidean (t,whitneySideHeight upper l h)‖<h:=by
    simpa [mem_ball,dist_eq_norm] using hz
  have h₀:=abs_lt.mp ((microscopic_coordinate_abs_le (z-microscopicEuclidean (t,whitneySideHeight upper l h)) 0).trans_lt hd)
  have h₁:=abs_lt.mp ((microscopic_coordinate_abs_le (z-microscopicEuclidean (t,whitneySideHeight upper l h)) 1).trans_lt hd)
  change -h<z 0-t ∧ z 0-t<h at h₀
  change -h<z 1-whitneySideHeight upper l h ∧ z 1-whitneySideHeight upper l h<h at h₁
  cases upper <;> simp [whitneySideHeight] at h₁ <;>
    exact ⟨by linarith [h₀.1],by linarith [h₁.1,h₁.2],by linarith [h₁.1,h₁.2]⟩

private theorem microscopic_dist_vertical (t h h':ℝ):
    dist (microscopicEuclidean (t,h)) (microscopicEuclidean (t,h'))=|h-h'|:=by
  rw [dist_eq_norm,PiLp.norm_eq_of_L2]
  simp [microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

private theorem microscopic_dist_horizontal (t t' h:ℝ):
    dist (microscopicEuclidean (t,h)) (microscopicEuclidean (t',h))=|t-t'|:=by
  rw [dist_eq_norm,PiLp.norm_eq_of_L2]
  simp [microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

/-- One actual Whitney mean step, with the enclosing disk of radius
h/4 and an explicit actual local Dirichlet energy bound. -/
theorem whitneySideMean_step (f:Plane→ℝ)(upper:Bool){tmin l t t' h h' E:ℝ}
    (hl:0<l)(ht:tmin+l≤t)(hh:0<h)(hhL:h≤l/4)
    (hinc:h≤h')(hratio:h'≤(9/8)*h)
    (hd:dist (microscopicEuclidean (t,whitneySideHeight upper l h))
      (microscopicEuclidean (t',whitneySideHeight upper l h'))≤h/8)
    (hf:ContDiffOn ℝ ∞ f (whitneyStrip tmin l))
    (hE:∀ c r,0<r→ball c (4*r)⊆whitneyStrip tmin l→diskDirichletEnergy f c r≤E):
    |whitneySideMean f upper l t' h'-whitneySideMean f upper l t h|≤2*whitneySingleBound E:=by
  let c:=microscopicEuclidean (t,whitneySideHeight upper l h)
  let c':=microscopicEuclidean (t',whitneySideHeight upper l h')
  let R:=h/4
  have hR:0<R:=by dsimp [R]; positivity
  have hsub:ball c' (h'/64)⊆ball c R:=by
    intro z hz
    rw [mem_ball] at *
    have H:=dist_triangle z c' c
    have hd':dist c' c≤h/8:=by rw [dist_comm]; exact hd
    dsimp [R]
    linarith
  have hinside:ball c (4*R)⊆whitneyStrip tmin l:=by
    dsimp [R,c]
    rw [show 4*(h/4)=h by ring]
    exact whitney_ball_inside upper hl ht hh hhL
  exact diskMean_two_subdisks_le hR (by dsimp [R]; linarith) (by unfold R; ring_nf; exact le_rfl)
    c c' c hsub (ball_subset_ball (by dsimp [R]; linarith))
    (hf.mono hinside) (hE c R hR hinside)

/-- The lower-edge instance of the actual Whitney step. -/
theorem whitneyMean_step (f:Plane→ℝ){tmin l t t' h h' E:ℝ}
    (hl:0<l)(ht:tmin+l≤t)(hh:0<h)(hhL:h≤l/4)
    (hinc:h≤h')(hratio:h'≤(9/8)*h)
    (hd:dist (microscopicEuclidean (t,h)) (microscopicEuclidean (t',h'))≤h/8)
    (hf:ContDiffOn ℝ ∞ f (whitneyStrip tmin l))
    (hE:∀ c r,0<r→ball c (4*r)⊆whitneyStrip tmin l→diskDirichletEnergy f c r≤E):
    |whitneyMean f t' h'-whitneyMean f t h|≤2*whitneySingleBound E:=
  whitneySideMean_step f false hl ht hh hhL hinc hratio hd hf hE

/-- Explicit constant depending only on the local Dirichlet bound,
not on the function, height, translation or strip width. -/
def whitneyChainConstant (E:ℝ):ℝ :=
  (2*whitneySingleBound E)*(3+(Real.log (9/8))⁻¹+32)

theorem whitneyChainConstant_nonneg (E:ℝ):0≤whitneyChainConstant E:=by
  have h:=whitneySingleBound_nonneg E
  have hq:0<Real.log (9/8):=Real.log_pos (by norm_num)
  unfold whitneyChainConstant
  positivity

/-- The (3.5) logarithmic comparison on actual disk means. A true
gradient-energy premise on interior balls is the one supplied by the
cutoff calculation; no boundary value or density comparison enters. -/
theorem whitneySideMean_log_bound (f:Plane→ℝ)(upper:Bool){tmin l E:ℝ}
    (hl:0<l)
    (hf:ContDiffOn ℝ ∞ f (whitneyStrip tmin l))
    (hE:∀ c r,0<r→ball c (4*r)⊆whitneyStrip tmin l→diskDirichletEnergy f c r≤E):
    ∀ t t₀ h,tmin+l≤t→tmin+l≤t₀→0<h→h≤l/4→
      |whitneySideMean f upper l t h-whitneySideMean f upper l t₀ (l/4)|≤
        whitneyChainConstant E*(1+|Real.log (h/l)|+|t-t₀|/l):=by
  let K:=2*whitneySingleBound E
  have hK:0≤K:=mul_nonneg (by norm_num) (whitneySingleBound_nonneg E)
  let q:ℝ:=Real.log (9/8)
  have hq:0<q:=Real.log_pos (by norm_num)
  intro t t₀ h ht ht₀ hh hhL
  have hv:=whitney_vertical_chain (whitneySideMean f upper l t) hh hhL hK
    (fun x y hx hxy hyx hyL=>whitneySideMean_step f upper hl ht hx (hxy.trans hyL) hxy hyx
      (by
        rw [microscopic_dist_vertical]
        cases upper <;> simp [whitneySideHeight]
        · rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_nonneg (by linarith)]
          linarith) hf hE)
  have hhoriz:=whitney_horizontal_chain (fun s=>whitneySideMean f upper l s (l/4)) ht ht₀
    (show 0<l/32 by positivity) hK
    (fun x y hx hy hxy=>whitneySideMean_step f upper hl hx (by positivity : 0<l/4) le_rfl le_rfl
      (by linarith : l/4≤(9/8)*(l/4))
      (by rw [microscopic_dist_horizontal,abs_sub_comm]; linarith) hf hE)
  have hlog : Real.log ((l/4)/h)≤|Real.log (h/l)|:=by
    have hlog' := Real.log_le_log (div_pos (by positivity : 0<l/4) hh)
      (div_le_div_of_nonneg_right (by linarith : l/4≤l) hh.le)
    rw [Real.log_div hl.ne' hh.ne'] at hlog'
    rw [Real.log_div hh.ne' hl.ne',abs_of_nonpos (by
      apply sub_nonpos.mpr
      exact Real.log_le_log hh (by linarith))]
    linarith
  have hv':|whitneySideMean f upper l t h-whitneySideMean f upper l t (l/4)|≤K*(|Real.log (h/l)|/q+1):=by
    rw [abs_sub_comm]
    exact hv.trans (by dsimp [q]; gcongr)
  have hh':|whitneySideMean f upper l t (l/4)-whitneySideMean f upper l t₀ (l/4)|≤K*(32*(|t-t₀|/l)+2):=by
    convert hhoriz using 1; field_simp [hl.ne']
  have hsum : |whitneySideMean f upper l t h-whitneySideMean f upper l t₀ (l/4)|≤
      K*(|Real.log (h/l)|/q+1)+K*(32*(|t-t₀|/l)+2):=by
    calc
      _ = |(whitneySideMean f upper l t h-whitneySideMean f upper l t (l/4))+
          (whitneySideMean f upper l t (l/4)-whitneySideMean f upper l t₀ (l/4))|:=by ring_nf
      _ ≤ _:= (abs_add_le _ _).trans (add_le_add hv' hh')
  apply hsum.trans
  have hA:0≤|Real.log (h/l)|:=abs_nonneg _
  have hB:0≤|t-t₀|/l:=by positivity
  have hq':0≤q⁻¹:=by positivity
  have hbr:|Real.log (h/l)|/q+1+(32*(|t-t₀|/l)+2)≤
      (3+q⁻¹+32)*(1+|Real.log (h/l)|+|t-t₀|/l):=by
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg hA hq',mul_nonneg hB hq']
  change K*(|Real.log (h/l)|/q+1)+K*(32*(|t-t₀|/l)+2)≤
    K*(3+q⁻¹+32)*(1+|Real.log (h/l)|+|t-t₀|/l)
  convert mul_le_mul_of_nonneg_left hbr hK using 1 <;> ring

/-- The lower-edge special case. The general theorem above also
handles the upper edge with the same constant and actual disks. -/
theorem whitneyMean_log_bound (f:Plane→ℝ){tmin l E:ℝ}
    (hl:0<l)(hf:ContDiffOn ℝ ∞ f (whitneyStrip tmin l))
    (hE:∀ c r,0<r→ball c (4*r)⊆whitneyStrip tmin l→diskDirichletEnergy f c r≤E):
    ∀ t t₀ h,tmin+l≤t→tmin+l≤t₀→0<h→h≤l/4→
      |whitneyMean f t h-whitneyMean f t₀ (l/4)|≤
        whitneyChainConstant E*(1+|Real.log (h/l)|+|t-t₀|/l):=
  whitneySideMean_log_bound f false hl hf hE

/-- A fixed finite chain between the two middle reference disks.
Both radii are l/256, and all enclosing disks stay in the actual
strip. This connects both boundary chains to one common mean. -/
theorem whitney_middle_mean_comparison (f:Plane→ℝ){tmin l E t:ℝ}
    (hl:0<l)(ht:tmin+l≤t)(hf:ContDiffOn ℝ ∞ f (whitneyStrip tmin l))
    (hE:∀ c r,0<r→ball c (4*r)⊆whitneyStrip tmin l→diskDirichletEnergy f c r≤E):
    |whitneySideMean f true l t (l/4)-whitneyMean f t (l/4)|≤
      32*whitneySingleBound E:=by
  let y (k:ℕ):ℝ:=l/4+(k:ℝ)*(l/32)
  let m (k:ℕ):ℝ:=diskMean f (microscopicEuclidean (t,y k)) (l/256)
  have hstep (k:ℕ)(hk:k<16):|m (k+1)-m k|≤2*whitneySingleBound E:=by
    let c:=microscopicEuclidean (t,y k)
    let c':=microscopicEuclidean (t,y (k+1))
    let R:=l/16
    have hR:0<R:=by dsimp [R]; positivity
    have hs₁:ball c (l/256)⊆ball c R:=ball_subset_ball (by dsimp [R]; linarith)
    have hs₂:ball c' (l/256)⊆ball c R:=by
      intro z hz
      have hd:dist c' c=l/32:=by
        dsimp [c',c,y]
        rw [microscopic_dist_vertical,Nat.cast_succ,
          show l/4+((k:ℝ)+1)*(l/32)-(l/4+(k:ℝ)*(l/32))=l/32 by ring,
          abs_of_pos (by positivity)]
      rw [mem_ball] at hz ⊢
      dsimp [R]
      linarith [dist_triangle z c' c]
    have hin:ball c (4*R)⊆whitneyStrip tmin l:=by
      intro z hz
      have hd:‖z-c‖<l/4:=by simpa [R,mem_ball,dist_eq_norm,show 4*(l/16)=l/4 by ring] using hz
      have h₀:=abs_lt.mp ((microscopic_coordinate_abs_le (z-c) 0).trans_lt hd)
      have h₁:=abs_lt.mp ((microscopic_coordinate_abs_le (z-c) 1).trans_lt hd)
      change -(l/4)<z 0-t ∧ z 0-t<l/4 at h₀
      change -(l/4)<z 1-y k ∧ z 1-y k<l/4 at h₁
      have hk':(k:ℝ)≤16:=by exact_mod_cast hk.le
      have hy₁:l/4≤y k:=by dsimp [y]; linarith [mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (show 0≤l/32 by positivity)]
      have hy₂:y k≤3*l/4:=by dsimp [y]; nlinarith
      exact ⟨by linarith [h₀.1],by linarith [h₁.1],by linarith [h₁.2]⟩
    exact diskMean_two_subdisks_le hR (by dsimp [R]; ring_nf; exact le_rfl)
      (by dsimp [R]; ring_nf; exact le_rfl) c c' c hs₂ hs₁ (hf.mono hin) (hE c R hR hin)
  have h:=abs_diff_chain m 16 hstep
  have h0:m 0=whitneyMean f t (l/4):=by
    simp [m,y,whitneyMean,show (l/4)/64=l/256 by ring]
  have h16:m 16=whitneySideMean f true l t (l/4):=by
    simp [m,y,whitneySideMean,whitneySideHeight,show (l/4)/64=l/256 by ring]
    ring_nf
  rw [h0,h16] at h
  norm_num at h
  linarith

def whitneyCommonConstant (E:ℝ):ℝ:=whitneyChainConstant E+32*whitneySingleBound E

/-- The two true Whitney chains with one common reference mean,
uniformly in the function and translated window. -/
theorem whitneySideMean_common_reference_bound (f:Plane→ℝ)(upper:Bool){tmin l E:ℝ}
    (hl:0<l)(hf:ContDiffOn ℝ ∞ f (whitneyStrip tmin l))
    (hE:∀ c r,0<r→ball c (4*r)⊆whitneyStrip tmin l→diskDirichletEnergy f c r≤E):
    ∀t t₀ h,tmin+l≤t→tmin+l≤t₀→0<h→h≤l/4→
      |whitneySideMean f upper l t h-whitneyMean f t₀ (l/4)|≤
        whitneyCommonConstant E*(1+|Real.log (h/l)|+|t-t₀|/l):=by
  intro t t₀ h ht ht₀ hh hhL
  have hmain:=whitneySideMean_log_bound f upper hl hf hE t t₀ h ht ht₀ hh hhL
  have hmid:|whitneySideMean f upper l t₀ (l/4)-whitneyMean f t₀ (l/4)|≤
      32*whitneySingleBound E:=by
    cases upper
    · change |whitneyMean f t₀ (l/4)-whitneyMean f t₀ (l/4)|≤_
      rw [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (whitneySingleBound_nonneg E)
    · exact whitney_middle_mean_comparison f hl ht₀ hf hE
  let A:=1+|Real.log (h/l)|+|t-t₀|/l
  have hA:1≤A:=by dsimp [A]; linarith [abs_nonneg (Real.log (h/l)),div_nonneg (abs_nonneg (t-t₀)) hl.le]
  have hK:0≤32*whitneySingleBound E:=mul_nonneg (by norm_num) (whitneySingleBound_nonneg E)
  calc
    _=|(whitneySideMean f upper l t h-whitneySideMean f upper l t₀ (l/4))+
        (whitneySideMean f upper l t₀ (l/4)-whitneyMean f t₀ (l/4))|:=by ring_nf
    _≤_:= (abs_add_le _ _).trans (add_le_add hmain hmid)
    _≤whitneyChainConstant E*A+(32*whitneySingleBound E)*A:=
      add_le_add le_rfl (le_mul_of_one_le_right hK hA)
    _=_:=by unfold whitneyCommonConstant A; ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
