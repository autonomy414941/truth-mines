import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.EinsteinTensor
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter Topology
noncomputable section

open Bundle FiberBundle TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace StaticLength
variable {L c κ Λ t : ℝ} {F Y : ℝ → ℝ}
def interiorRate (F Y : ℝ → ℝ) (Λ L : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 L, 0 < F x ∧ DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ Y x ∧
    deriv Y x + Λ + (Y x - deriv F x/2)^2 / F x ≤ 0

theorem interiorRate.decreasing (h : interiorRate F Y Λ L) (hl : 0 ≤ Λ) :
    AntitoneOn Y (Ioo 0 L) := by
  have ds : DifferentiableOn ℝ Y (Ioo 0 L) :=
    fun x hx => (h x hx).2.2.1.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 L) ds.continuousOn (ds.mono interior_subset)
  intro x hx
  obtain ⟨hp,_,_,a⟩ := h x (interior_subset hx)
  linarith [div_nonneg (sq_nonneg (Y x - deriv F x/2)) hp.le]

/-- No boundary value or a priori bound on the expansion Y. -/
theorem inner (h : interiorRate F Y Λ L) (hl : 0 ≤ Λ) (hc : 0 < c)
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*x)
    (grad : ∀ k > κ, ∀ᶠ x in 𝓝[>] 0, deriv F x / 2 ≤ k)
    (ht : t ∈ Ioo 0 L) : Y t ≤ κ := by
  by_contra! big
  obtain ⟨k,hk,kt⟩ := exists_between big
  obtain ⟨a,ha,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (grad k hk)
  let b := min a t
  have hb : 0 < b := lt_min (show 0 < a from ha) ht.1
  have part (x : ℝ) (hx : x ∈ Ioo 0 b) : x ∈ Ioo 0 L :=
    ⟨hx.1, lt_trans (lt_min_iff.mp hx.2).2 ht.2⟩
  have gap (x : ℝ) (hx : x ∈ Ioo 0 b) : 0 < Y x - k :=
    sub_pos.mpr (lt_of_lt_of_le kt (h.decreasing hl (part x hx) ht
      (lt_min_iff.mp hx.2).2.le))
  let g := fun x => Real.log x - c * (Y x - k)⁻¹
  have rate (x : ℝ) (hx : x ∈ Ioo 0 b) :
      HasDerivAt g (1/x - c * (-deriv Y x/(Y x-k)^2)) x :=
    ((hasDerivAt_id' x).log hx.1.ne').sub
      ((((h x (part x hx)).2.2.1.hasDerivAt.sub_const k).inv (gap x hx).ne').const_mul c)
  have gd : DifferentiableOn ℝ g (Ioo 0 b) :=
    fun x hx => (rate x hx).differentiableAt.differentiableWithinAt
  have gm : AntitoneOn g (Ioo 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 b) gd.continuousOn (gd.mono interior_subset)
    intro x hxi
    have hx := interior_subset hxi
    obtain ⟨hp,_,_,hy⟩ := h x (part x hx)
    have a0 : deriv F x / 2 ≤ k := hg ⟨hx.1,(lt_min_iff.mp hx.2).1⟩
    have df : (Y x-k)^2 / F x ≤ -deriv Y x := by
      have a1 := gap x hx
      have sq : (Y x-k)^2 ≤ (Y x-deriv F x/2)^2 := by gcongr
      linarith [div_le_div_of_nonneg_right sq hp.le]
    have m : (1:ℝ)/x ≤ c * (-deriv Y x/(Y x-k)^2) := by
      have a1 := gap x hx
      have a2 := hx.1
      calc
        _ ≤ c * ((Y x-k)^2 / F x / (Y x-k)^2) := by
          have q := bound x (part x hx)
          field_simp
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right df (sq_nonneg _)) hc.le
    rw [(rate x hx).deriv]
    exact sub_nonpos.mpr m
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hb
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 z := Ioo_mem_nhdsGT hz.1
  obtain ⟨x,hx,small⟩ := (near.and (Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (g z)))).exists
  have xb : x ∈ Ioo 0 b := ⟨hx.1,hx.2.trans hz.2⟩
  exact (gm xb hz hx.2.le).not_gt ((sub_le_self (Real.log x)
    (mul_nonneg hc.le (inv_nonneg.mpr (gap x xb).le))).trans_lt small)

theorem reverseRate (h : interiorRate F Y Λ L)
    (hl : 0 ≤ Λ) (hc : 0 < c) (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*(L-x))
    (grad : ∀ k > κ, ∀ᶠ x in 𝓝[>] 0, -deriv F (L-x) / 2 ≤ k)
    (ht : t ∈ Ioo 0 L) : -Y t ≤ κ := by
  have flip {x} (hx : x ∈ Ioo 0 L) : L-x ∈ Ioo 0 L := ⟨sub_pos.2 hx.2,sub_lt_self _ hx.1⟩
  let G := fun x => F (L-x)
  let Z := fun x => -Y (L-x)
  have g (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt G (-deriv F (L-x)) x := by
    simpa [Function.comp_def, G] using
      (h _ (flip hx)).2.1.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub L)
  have he : interiorRate G Z Λ L := by
    intro x hx
    obtain ⟨p,_,d,e⟩ := h _ (flip hx)
    have z : HasDerivAt Z (deriv Y (L-x)) x := by
      simpa [Function.comp_def, Z] using!
        (d.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub L)).neg
    refine ⟨p,(g x hx).differentiableAt,z.differentiableAt,?_⟩
    rw [z.deriv,(g x hx).deriv]
    unfold Z G
    rw [show (-Y (L-x)- -deriv F (L-x)/2)^2 = (Y (L-x)-deriv F (L-x)/2)^2 by ring]
    exact e
  have a : ∀ x ∈ Ioo 0 L, G x ≤ c*x := fun x hx => by
    simpa [G] using bound _ (flip hx)
  have b : ∀ k > κ, ∀ᶠ x in 𝓝[>] 0, deriv G x / 2 ≤ k := by
    intro k hk
    filter_upwards [grad k hk,Ioo_mem_nhdsGT (ht.1.trans ht.2)] with x hg hx
    rwa [(g x hx).deriv]
  simpa [Z] using inner he hl hc a b (flip ht)

def flux (F Y : ℝ → ℝ) (Λ a b x : ℝ) :=
  (a+b*x)^2*Y x - F x * (a+b*x)*b + Λ*(a*a*x + a*b*x^2 + b^2*x^3/3)

theorem balance (h : interiorRate F Y Λ L) (a b : ℝ) (ht : t ∈ Ioo 0 L) :
    DifferentiableAt ℝ (flux F Y Λ a b) t ∧
    deriv (flux F Y Λ a b) t +
      ((a+b*t)*(Y t-deriv F t/2)-F t*b)^2/F t ≤ 0 := by
  obtain ⟨hp,df,dy,e⟩ := h _ ht
  have x := hasDerivAt_id' t
  have u := (x.const_mul b).const_add a
  have dh := ((((u.fun_pow 2).mul dy.hasDerivAt).sub
    ((df.hasDerivAt.mul u).mul_const b)).add
    ((((x.const_mul (a*a)).add ((x.fun_pow 2).const_mul (a*b))).add
    (((x.fun_pow 3).const_mul (b^2)).div_const 3)).const_mul Λ))
  refine ⟨dh.differentiableAt,?_⟩
  have d : deriv (flux F Y Λ a b) t = _ := dh.deriv
  rw [d]
  have h' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a+b*t)) e
  field_simp at h' ⊢
  linear_combination 3*h'

theorem decreasingFlux (h : interiorRate F Y Λ L) (a b : ℝ) :
    AntitoneOn (flux F Y Λ a b) (Ioo 0 L) := by
  have ds : DifferentiableOn ℝ (flux F Y Λ a b) (Ioo 0 L) :=
    fun _ hx => (balance h a b hx).1.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 L) ds.continuousOn (ds.mono interior_subset)
  intro x hx
  have d := (balance h a b (interior_subset hx)).2
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
    (h _ (interior_subset hx)).1.le)) d

theorem leftFlux (h : interiorRate F Y Λ L) (hl : 0 ≤ Λ) (hc : 0 < c)
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*x)
    (grad : ∀ k > κ, ∀ᶠ x in 𝓝[>] 0, deriv F x / 2 ≤ k)
    (a b : ℝ) (ht : t ∈ Ioo 0 L) :
    flux F Y Λ a b t ≤ κ*a^2 := by
  have fs : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun x : ℝ => c*x) (𝓝[>] 0) (𝓝 0) by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (show ContinuousAt (fun x => c*x) 0 by fun_prop).tendsto))
    · filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with x hx using (h _ hx).1.le
    · filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with x hx using bound _ hx
  have lim : Tendsto (flux F (fun _ => κ) Λ a b) (𝓝[>] 0) (𝓝 (κ*a^2)) := by
    unfold flux
    rw [mul_comm κ]
    have g : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero,sub_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,zero_div] using
      (((((tendsto_const_nhds (x := a)).add (g.const_mul b)).pow 2).mul_const κ).sub
        ((fs.mul ((tendsto_const_nhds (x := a)).add (g.const_mul b))).mul_const b)).add
        (((g.const_mul (a*a)).add ((g.pow 2).const_mul (a*b))).add
          (((g.pow 3).const_mul (b^2)).div_const 3) |>.const_mul Λ)
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
  have xl : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans ht.2⟩
  exact (decreasingFlux h a b xl ht hx.2.le).trans (by
    unfold flux
    gcongr
    exact inner h hl hc bound grad xl)

theorem rightFlux (h : interiorRate F Y Λ L) (hl : 0 ≤ Λ) (hc : 0 < c)
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*(L-x))
    (grad : ∀ k > κ, ∀ᶠ x in 𝓝[>] 0, -deriv F (L-x) / 2 ≤ k)
    (a b : ℝ) (ht : t ∈ Ioo 0 L) :
    -(κ*(a+b*L)^2) + Λ*(a*a*L + a*b*L^2 + b^2*L^3/3) ≤ flux F Y Λ a b t := by
  have fs : Tendsto F (𝓝[<] L) (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun x : ℝ => c*(L-x)) (𝓝[<] L) (𝓝 0) by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio L)
        (show ContinuousAt (fun x => c*(L-x)) L by fun_prop).tendsto))
    · filter_upwards [Ioo_mem_nhdsLT (ht.1.trans ht.2)] with x hx using (h _ hx).1.le
    · filter_upwards [Ioo_mem_nhdsLT (ht.1.trans ht.2)] with x hx using bound _ hx
  have lim : Tendsto (flux F (fun _ => -κ) Λ a b) (𝓝[<] L)
      (𝓝 (-(κ*(a+b*L)^2) + Λ*(a*a*L + a*b*L^2 + b^2*L^3/3))) := by
    unfold flux
    have g : Tendsto (fun x : ℝ => x) (𝓝[<] L) (𝓝 L) := nhdsWithin_le_nhds
    rw [mul_comm κ]
    simpa only [sub_zero,zero_mul,mul_neg] using
      (((((tendsto_const_nhds (x := a)).add (g.const_mul b)).pow 2).mul_const (-κ)).sub
        ((fs.mul ((tendsto_const_nhds (x := a)).add (g.const_mul b))).mul_const b)).add
        (((g.const_mul (a*a)).add ((g.pow 2).const_mul (a*b))).add
          (((g.pow 3).const_mul (b^2)).div_const 3) |>.const_mul Λ)
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT ht.2] with x hx
  have xl : x ∈ Ioo 0 L := ⟨ht.1.trans hx.1,hx.2⟩
  apply le_trans _ (decreasingFlux h a b ht xl hx.1.le)
  have lo := reverseRate h hl hc bound grad xl
  unfold flux
  gcongr
  linarith

theorem matrix (h : interiorRate F Y Λ L) (hl : 0 ≤ Λ) (hc : 0 < c)
    (len : 0 < L) {A B : ℝ}
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*x ∧ F x ≤ c*(L-x))
    (left : ∀ k > A, ∀ᶠ x in 𝓝[>] 0, deriv F x / 2 ≤ k)
    (right : ∀ k > B, ∀ᶠ x in 𝓝[>] 0, -deriv F (L-x) / 2 ≤ k) (v w : ℝ) :
    Λ*L*(v^2+v*w+w^2)/3 ≤ A*v^2+B*w^2 := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr len
  let b := (w-v)/L
  have a := (rightFlux h hl hc (fun x hx => (bound x hx).2) right v b ht).trans
    (leftFlux h hl hc (fun x hx => (bound x hx).1) left v b ht)
  dsimp [b] at a
  field_simp at a ⊢
  linarith

theorem sharp {A B x : ℝ} (ha : 0 < A) (hb : 0 < B)
    (m : ∀ v w : ℝ, x*(v^2+v*w+w^2)/3 ≤ A*v^2+B*w^2) :
    x ≤ 2*(A+B) - Real.sqrt ((A+B)^2 + 3*(A-B)^2) := by
  let R := Real.sqrt ((A+B)^2 + 3*(A-B)^2)
  let H := A+B+R
  have hR : R^2 = (A+B)^2 + 3*(A-B)^2 := Real.sq_sqrt (by positivity)
  have hh : 0 < H := by unfold H R; positivity
  let v := H - 3*(A-B)
  let w := H + 3*(A-B)
  have den : 0 < (v^2+v*w+w^2)/3 := by
    have e : (v^2+v*w+w^2)/3 = H^2 + 3*(A-B)^2 := by unfold v w; ring
    rw [e]
    positivity
  have e : (2*(A+B)-R)*((v^2+v*w+w^2)/3) = A*v^2+B*w^2 := by
    unfold v w H
    linear_combination -(A+B+R)*hR
  exact (mul_le_mul_iff_left₀ den).mp (by rw [e, ← mul_div_assoc]; exact m v w)

theorem equalityFlux (h : interiorRate F Y Λ L) (hl : 0 ≤ Λ) (hc : 0 < c)
    {A B a b : ℝ} (ht : t ∈ Ioo 0 L)
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*x ∧ F x ≤ c*(L-x))
    (left : ∀ k > A, ∀ᶠ x in 𝓝[>] 0, deriv F x / 2 ≤ k)
    (right : ∀ k > B, ∀ᶠ x in 𝓝[>] 0, -deriv F (L-x) / 2 ≤ k)
    (hit : A*a^2+B*(a+b*L)^2 = Λ*(a*a*L+a*b*L^2+b^2*L^3/3)) :
    (a+b*t)*(Y t-deriv F t/2) = F t*b ∧
    deriv (flux F Y Λ a b) t = 0 := by
  have eq : flux F Y Λ a b =ᶠ[𝓝 t] fun _ => A*a^2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have e := rightFlux h hl hc (fun x h => (bound x h).2) right a b hx
    exact le_antisymm (leftFlux h hl hc (fun x h => (bound x h).1) left a b hx)
      (by linarith)
  have dz : deriv (flux F Y Λ a b) t = 0 := eq.deriv_eq.trans (deriv_const _ _)
  have d := (balance h a b ht).2
  rw [dz,zero_add,div_le_iff₀ (h t ht).1,zero_mul] at d
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _))),dz⟩


end StaticLength

namespace StaticLength
variable {F a b c d : ℝ → ℝ} {x Λ : ℝ}

def wr (a b c d : ℝ → ℝ) (s : ℝ) :=
  a s*deriv b s - b s*deriv a s + c s*deriv d s - d s*deriv c s

def det (a b c d : ℝ → ℝ) (s : ℝ) := a s*d s-b s*c s

theorem discr (a b c d i j k l : ℝ)
    (w : a*j-b*i + c*l-d*k = 0) :
    0 ≤ (i*d+a*l-j*c-b*k)^2 - 4*(a*d-b*c)*(i*l-j*k) := by
  have id : (i*d+a*l-j*c-b*k)^2 - 4*(a*d-b*c)*(i*l-j*k) =
      (i*d-j*c-a*l+b*k)^2+4*(a*j-b*i)^2 := by
    linear_combination -4*(a*j-b*i)*w
  rw [id]
  positivity

theorem ddet (a b c d : ℝ → ℝ) (x : ℝ)
    (a1 : DifferentiableAt ℝ a x) (b1 : DifferentiableAt ℝ b x)
    (c1 : DifferentiableAt ℝ c x) (d1 : DifferentiableAt ℝ d x) :
    HasDerivAt (det a b c d) (deriv a x*d x+a x*deriv d x -
      (deriv b x*c x+b x*deriv c x)) x :=
  (a1.hasDerivAt.mul d1.hasDerivAt).sub (b1.hasDerivAt.mul c1.hasDerivAt)

theorem d2det {J : Set ℝ} (ho : IsOpen J) (hx : x ∈ J)
    (d1 : ∀ y ∈ J, DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
      DifferentiableAt ℝ c y ∧ DifferentiableAt ℝ d y)
    {u v w z : ℝ}
    (aa : HasDerivAt (deriv a) (-(u*a x+v*c x)) x)
    (bb : HasDerivAt (deriv b) (-(u*b x+v*d x)) x)
    (cc : HasDerivAt (deriv c) (-(w*a x+z*c x)) x)
    (dd : HasDerivAt (deriv d) (-(w*b x+z*d x)) x) :
    HasDerivAt (deriv (det a b c d)) (-(u+z)*det a b c d x +
      2*det (deriv a) (deriv b) (deriv c) (deriv d) x) x := by
  obtain ⟨da,db,dc,de⟩ := d1 x hx
  have h := ((aa.mul de.hasDerivAt).add (da.hasDerivAt.mul dd)).sub
    ((bb.mul dc.hasDerivAt).add (db.hasDerivAt.mul cc))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s => deriv a s*d s + a s*deriv d s -
    (deriv b s*c s + b s*deriv c s)) ?_ ?_
  · convert h using 1
    unfold det
    ring
  · filter_upwards [ho.mem_nhds hx] with y hy
    obtain ⟨a',b',c',d'⟩ := d1 y hy
    exact (ddet a b c d y a' b' c' d').deriv

def expand (F a b c d : ℝ → ℝ) (s : ℝ) : ℝ :=
  F s * deriv (det a b c d) s / (2*det a b c d s)

theorem getRate {ρ : ℝ} (hp : 0 < F x) (hf : DifferentiableAt ℝ F x)
    (rc : 2*Λ/F x + 2*(deriv F x/(2*F x))^2 ≤ ρ)
    (hn : det a b c d x ≠ 0) (hw : wr a b c d x = 0)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (h2 : HasDerivAt (deriv (det a b c d)) (-ρ*det a b c d x +
      2*det (deriv a) (deriv b) (deriv c) (deriv d) x) x) :
    DifferentiableAt ℝ (expand F a b c d) x ∧
    deriv (expand F a b c d) x + Λ +
      (expand F a b c d x - deriv F x/2)^2 / F x ≤ 0 := by
  have hj := ddet a b c d x ha hb hc hd
  have h := (hf.hasDerivAt.mul h2).div (hj.const_mul 2)
    (mul_ne_zero (by norm_num) hn)
  refine ⟨h.differentiableAt,?_⟩
  have hy : deriv (expand F a b c d) x = _ := h.deriv
  have discrim : 0 ≤ deriv (det a b c d) x ^ 2 -
      4 * det a b c d x * det (deriv a) (deriv b) (deriv c) (deriv d) x := by
    rw [hj.deriv,← sub_sub]
    exact discr _ _ _ _ _ _ _ _ hw
  rw [hy,← hj.deriv]
  unfold expand
  simp only [Pi.mul_apply]
  have pos : 0 < 4*F x*det a b c d x^2 := by positivity
  have al := mul_nonneg (sq_nonneg (F x)) discrim
  have be := mul_le_mul_of_nonneg_left rc
    (show 0 ≤ 2*F x^2*det a b c d x^2 by positivity)
  apply (mul_le_mul_iff_right₀ pos).mp
  field_simp
  try rw [mul_div_cancel_left₀ _ hn]
  field_simp at be
  linarith only [be,al]

end StaticLength

open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace StaticLength
section Curve

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (g : PseudoRiemannianMetric 𝓘(ℝ,E) M)
  (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
  (ht : D.torsion = 0)
  {γ : ℝ → M} {P : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)} {J : Set ℝ} {x : ℝ}

def tidal (p : M) (u : TangentSpace 𝓘(ℝ,E) p) : TangentSpace 𝓘(ℝ,E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) p :=
  (((curvatureTensor D hs ht p).flip u).flip u).toLinearMap

def frame (p : M) (b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,E) p)) (u : TangentSpace 𝓘(ℝ,E) p) :=
  b 0 = u ∧ ∀ (v : TangentSpace 𝓘(ℝ,E) p) (i : Fin 3), b.repr v i = g.form p (b i) v

theorem radialZero (p : M) (u : TangentSpace 𝓘(ℝ,E) p) : tidal D hs ht p u u = 0 := by
  have h : tidal D hs ht p u u = -tidal D hs ht p u u :=
    curvature_skew D (extend E u) (extend E u) (extend E u) p
  have eq : (2 : ℝ) • tidal D hs ht p u u = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp eq).resolve_left two_ne_zero

theorem transverse (p : M) {b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,E) p)}
    {u : TangentSpace 𝓘(ℝ,E) p} (fr : frame g p b u) :
    ricciTensor D hs ht p u u =
      g.form p (b 1) (tidal D hs ht p u (b 1)) +
      g.form p (b 2) (tidal D hs ht p u (b 2)) := by
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ,E) p) (tidal D hs ht p u) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,LinearMap.toMatrix_apply,fr.2]
  rw [fr.1,radialZero,map_zero,zero_add]

theorem splitTidal (p : M) {b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,E) p)}
    {u : TangentSpace 𝓘(ℝ,E) p} (fr : frame g p b u) (v : TangentSpace 𝓘(ℝ,E) p) :
    tidal D hs ht p u v =
      g.form p (b 1) v • tidal D hs ht p u (b 1) +
      g.form p (b 2) v • tidal D hs ht p u (b 2) := by
  have e := congrArg (tidal D hs ht p u) (b.sum_repr v)
  rw [Fin.sum_univ_three] at e
  simp only [fr.2,map_add,map_smul] at e
  rw [fr.1,radialZero,smul_zero,zero_add] at e
  exact e.symm

variable (b : (t : ℝ) → Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,E) (γ t)))
def comp (P : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)) (i : Fin 3) (x : ℝ) :=
  g.form (γ x) (b x i) (P x)

structure Parallel (J : Set ℝ) : Prop where
  ortho : ∀ x ∈ J, frame g (γ x) (b x) (curveVelocity (I := 𝓘(ℝ,E)) γ x)
  reg : ∀ i, SmoothOn γ (fun t => b t i) J
  flat : ∀ i, ∀ x ∈ J, alongRate D γ (fun t => b t i) x = 0

variable (h : Parallel g D b J) (ho : IsOpen J)
  (hg : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ J) (met : g.Compatible D)

include h ho hg met in
theorem first (p : SmoothOn γ P J) (i : Fin 3) (hx : x ∈ J) :
    HasDerivAt (comp g b P i) (comp g b (alongRate D γ P) i x) x := by
  have a := ho.mem_nhds hx
  have e := metric_along_deriv g D met (hg.contMDiffAt a)
    ((h.reg i).contMDiffAt a) (p.contMDiffAt a)
  rw [h.flat i x hx,map_zero,zero_apply,zero_add] at e
  exact e

def entry (i j : Fin 3) (x : ℝ) :=
  g.form (γ x) (b x i) (tidal D hs ht (γ x) (curveVelocity (I := 𝓘(ℝ,E)) γ x) (b x j))

include h ho hg met in
theorem second (jp : IsJacobiOn D hs ht γ P J) (i : Fin 3) (hx : x ∈ J) :
    HasDerivAt (deriv (comp g b P i))
      (-(entry g D hs ht b i 1 x * comp g b P 1 x +
         entry g D hs ht b i 2 x * comp g b P 2 x)) x := by
  have h1 : deriv (comp g b P i) =ᶠ[𝓝 x] comp g b (alongRate D γ P) i := by
    filter_upwards [ho.mem_nhds hx] with t he using
      (first g D b h ho hg met jp.1 i he).deriv
  have d2 := (first g D b h ho hg met
    (alongRate_smoothOn D hs ho hg jp.1) i hx).congr_of_eventuallyEq h1
  have jy : alongRate D γ (alongRate D γ P) x =
      -tidal D hs ht (γ x) (curveVelocity (I := 𝓘(ℝ,E)) γ x) (P x) :=
    eq_neg_of_add_eq_zero_left (jp.2 x hx)
  convert d2 using 1
  unfold comp entry
  rw [jy,splitTidal g D hs ht _ (h.ortho x hx) (P x),map_neg,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

/-- Sharp obstruction for a geodesic in the timelike orbit metric.
The lower bound on the orbit Ricci tensor includes any extra twist square. -/
theorem twoEnds (met : g.Compatible D)
    {L c Λ A B : ℝ} {F : ℝ → ℝ} (len : 0 < L) (hl : 0 ≤ Λ)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < c)
    (geo : IsGeodesicOn D γ (Ioo 0 L)) (par : Parallel g D b (Ioo 0 L))
    (V W : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t))
    (jV : IsJacobiOn D hs ht γ V (Ioo 0 L))
    (jW : IsJacobiOn D hs ht γ W (Ioo 0 L))
    (span : ∀ x ∈ Ioo 0 L,
      det (comp g b V 1) (comp g b W 1) (comp g b V 2) (comp g b W 2) x ≠ 0)
    (lag : ∀ x ∈ Ioo 0 L,
      wr (comp g b V 1) (comp g b W 1) (comp g b V 2) (comp g b W 2) x = 0)
    (hf : ∀ x ∈ Ioo 0 L, 0 < F x ∧ DifferentiableAt ℝ F x)
    (ric : ∀ x ∈ Ioo 0 L, 2*Λ/F x + 2*(deriv F x/(2*F x))^2 ≤
      ricciTensor D hs ht (γ x) (curveVelocity (I := 𝓘(ℝ,E)) γ x) (curveVelocity (I := 𝓘(ℝ,E)) γ x))
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*x ∧ F x ≤ c*(L-x))
    (left : ∀ k > A, ∀ᶠ x in 𝓝[>] 0, deriv F x / 2 ≤ k)
    (right : ∀ k > B, ∀ᶠ x in 𝓝[>] 0, -deriv F (L-x) / 2 ≤ k) :
    Λ*L ≤ 2*(A+B) - Real.sqrt ((A+B)^2 + 3*(A-B)^2) := by
  refine sharp ha hb (matrix (Y := expand F (comp g b V 1) (comp g b W 1)
    (comp g b V 2) (comp g b W 2)) ?_ hl hc len bound left right)
  intro x hx
  obtain ⟨hp,df⟩ := hf x hx
  have v (i : Fin 3) {t : ℝ} (hy : t ∈ Ioo 0 L) := first g D b par isOpen_Ioo geo.1 met jV.1 i hy
  have w (i : Fin 3) {t : ℝ} (hy : t ∈ Ioo 0 L) := first g D b par isOpen_Ioo geo.1 met jW.1 i hy
  have e := ric x hx
  rw [transverse g D hs ht _ (par.ortho x hx)] at e
  refine ⟨hp,df,getRate hp df e (span x hx) (lag x hx) (v 1 hx).differentiableAt
    (w 1 hx).differentiableAt (v 2 hx).differentiableAt (w 2 hx).differentiableAt ?_⟩
  have v2 := second (x := x) g D hs ht b par isOpen_Ioo geo.1 met jV
  have w2 := second (x := x) g D hs ht b par isOpen_Ioo geo.1 met jW
  exact d2det isOpen_Ioo hx (fun y hy =>
    ⟨(v 1 hy).differentiableAt,(w 1 hy).differentiableAt,
      (v 2 hy).differentiableAt,(w 2 hy).differentiableAt⟩)
    (v2 1 hx) (w2 1 hx) (v2 2 hx) (w2 2 hx)

#print axioms twoEnds
end Curve
end StaticLength
