import HorizonConjugate
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set Filter Topology
noncomputable section

open Bundle FiberBundle TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace StaticLength
variable {F P Y R : ℝ → ℝ} {L t c : ℝ}

theorem monoNeg {G : ℝ → ℝ}
    (d : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ G s ∧ deriv G s ≤ 0) :
    AntitoneOn G (Ioo 0 L) := by
  have h : DifferentiableOn ℝ G (Ioo 0 L) :=
    fun s hs => (d s hs).1.differentiableWithinAt
  exact antitoneOn_of_deriv_nonpos (convex_Ioo 0 L) h.continuousOn (h.mono interior_subset)
    (fun s hs => (d s (interior_subset hs)).2)

theorem antiLimit {G : ℝ → ℝ} {C : ℝ}
    (hl : 0 < L) (a : AntitoneOn G (Ioo 0 L)) (b : ∀ s ∈ Ioo 0 L, G s ≤ C) :
    ∃ y, Tendsto G (𝓝[>] 0) (𝓝 y) := by
  let S := G '' (Ioo 0 L)
  have hs : S.Nonempty := (nonempty_Ioo.mpr hl).image G
  have ub : BddAbove S := ⟨C,by rintro _ ⟨s,he,rfl⟩; exact b s he⟩
  refine ⟨sSup S,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro v hv
    obtain ⟨_,⟨s,he,rfl⟩,e⟩ := exists_lt_of_lt_csSup hs hv
    filter_upwards [Ioo_mem_nhdsGT he.1] with t ht
    exact e.trans_le (a ⟨ht.1,ht.2.trans he.2⟩ he ht.2.le)
  · intro v hv
    filter_upwards [Ioo_mem_nhdsGT hl] with s he using
      (le_csSup ub (show G s ∈ S from ⟨s,he,rfl⟩)).trans_lt hv

/-- A strictly negative logarithmic derivative is incompatible with a bounded upper end. -/
theorem noLogDrop {G : ℝ → ℝ} {C d : ℝ} (hl : 0 < L)
    (hd : 0 < d) (b : ∀ s ∈ Ioo 0 L, G s ≤ C)
    (rate : ∀ s ∈ Ioo 0 L, DifferentiableAt ℝ G s ∧ s*deriv G s ≤ -d) : False := by
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hl
  let H := fun s => G s + d * Real.log s
  have a : AntitoneOn H (Ioo 0 L) := by
    apply monoNeg
    intro s hs
    obtain ⟨ds,e⟩ := rate s hs
    have dg := ds.hasDerivAt.add (((hasDerivAt_id' s).log hs.1.ne').const_mul d)
    refine ⟨dg.differentiableAt,?_⟩
    have q : deriv H s = _ := dg.deriv
    rw [q]
    have sp := hs.1
    field_simp
    linarith
  obtain ⟨s,hs,small⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 v from
    Ioo_mem_nhdsGT hv.1).and (Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot ((H v-C)/d)))).exists
  have he : s ∈ Ioo 0 L := ⟨hs.1,hs.2.trans hv.2⟩
  have q := a he hv hs.2.le
  have qt : G v + d*Real.log v - C > Real.log s * d := (lt_div_iff₀ hd).mp small
  unfold H at q
  linarith [b _ he]

/-- A trace Riccati bound, valid before a conjugate point. -/
def focus (F P Y : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 L, 0 < F t ∧ DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ P t ∧
    DifferentiableAt ℝ Y t ∧ deriv Y t + Y t ^ 2 +
      (deriv F t ^ 2 + deriv P t ^ 2)/(4 * F t ^ 2) ≤ 0

theorem focus.simple (h : focus F P Y L) (ht : t ∈ Ioo 0 L) : deriv Y t + Y t ^ 2 ≤ 0 := by
  obtain ⟨_,_,_,_,e⟩ := h _ ht
  linarith [show 0 ≤ (deriv F t ^ 2 + deriv P t ^ 2)/(4 * F t ^ 2) by positivity]

theorem focus.decr (h : focus F P Y L) : AntitoneOn Y (Ioo 0 L) :=
  monoNeg fun t ht => ⟨(h t ht).2.2.2.1,by linarith [h.simple ht,sq_nonneg (Y t)]⟩

theorem focus.cap (h : focus F P Y L) (ht : t ∈ Ioo 0 L) : t * Y t ≤ 1 := by
  rcases le_or_gt (Y t) 0 with H|H
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.1.le H).trans zero_le_one
  let U := fun s => s - (Y s)⁻¹
  have p (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 L := ⟨hs.1,hs.2.trans ht.2⟩
  have b (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < Y s := H.trans_le (h.decr (p s hs) ht hs.2.le)
  have a : AntitoneOn U (Ioo 0 t) := by
    apply monoNeg
    intro s hs
    have d := (hasDerivAt_id' s).sub
      ((h _ (p s hs)).2.2.2.1.hasDerivAt.inv (b s hs).ne')
    refine ⟨d.differentiableAt,?_⟩
    have q : deriv U s = _ := d.deriv
    rw [q]
    have pos := b s hs
    field_simp
    linarith [h.simple (p s hs)]
  have bnd (s : ℝ) (hs : s ∈ Ioo 0 t) : U s ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hs.1] with x hx
    have he : x ∈ Ioo 0 t := ⟨hx.1,hx.2.trans hs.2⟩
    exact (a he hs hx.2.le).trans (sub_le_self _ (inv_nonneg.mpr (b _ he).le))
  have ct : ContinuousAt U t :=
    continuousAt_id.sub ((h _ ht).2.2.2.1.continuousAt.inv₀ H.ne')
  have lo : U t ≤ 0 :=
    le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio t) ct.tendsto)
      (by filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs using bnd s hs)
  simpa [div_eq_mul_inv] using (le_div_iff₀ H).mp
    (show t ≤ 1/Y t by simpa [one_div] using sub_nonpos.mp lo)

def radius (F P : ℝ → ℝ) (t : ℝ) := Real.sqrt (F t ^ 2 + P t ^ 2)

theorem focus.radial (h : focus F P Y L) (ht : t ∈ Ioo 0 L) :
    F t ≤ radius F P t ∧ DifferentiableAt ℝ (radius F P) t ∧
    deriv (radius F P) t ^ 2 ≤ deriv F t ^ 2 + deriv P t ^ 2 := by
  obtain ⟨p,f,q,_⟩ := h _ ht
  have pos : 0 < F t ^ 2 + P t ^ 2 := by positivity
  have big : F t ≤ radius F P t := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have dr := ((f.hasDerivAt.fun_pow 2).add (q.hasDerivAt.fun_pow 2)).sqrt pos.ne'
  refine ⟨big,dr.differentiableAt,?_⟩
  have e : deriv (radius F P) t = _ := dr.deriv
  rw [e,Pi.add_apply,div_pow,mul_pow,Real.sq_sqrt pos.le]
  apply (div_le_iff₀ (by positivity)).mpr
  linear_combination 4 * sq_nonneg (F t*deriv P t-P t*deriv F t)

theorem radiusZero (f : Tendsto F (𝓝[>] 0) (𝓝 0)) (p : Tendsto P (𝓝[>] 0) (𝓝 0)) :
    Tendsto (radius F P) (𝓝[>] 0) (𝓝 0) := by
  simpa using! ((f.pow 2).add (p.pow 2)).sqrt

theorem zeroUpper {G : ℝ → ℝ} (h : AntitoneOn G (Ioo 0 L))
    (s : ∀ᶠ x in 𝓝[>] (0:ℝ), G x ≤ R x)
    (hr : Tendsto R (𝓝[>] 0) (𝓝 0)) (ht : t ∈ Ioo 0 L) : G t ≤ 0 := by
  apply ge_of_tendsto hr
  filter_upwards [Ioo_mem_nhdsGT ht.1,s] with x hx b
  exact (h ⟨hx.1,hx.2.trans ht.2⟩ ht hx.2.le).trans b

/-- Near a regular stationary zero the squared physical gradient is at most
a constant times the modulus of the Ernst displacement. -/
theorem focus.firstBound (h : focus F P Y L) (hc : 0 < c)
    (f0 : Tendsto F (𝓝[>] 0) (𝓝 0))
    (speed : ∀ t ∈ Ioo 0 L, F t * (deriv F t ^ 2 + deriv P t ^ 2) ≤ c^2 * radius F P t)
    (ht : t ∈ Ioo 0 L) : F t ^ 2 ≤ (3*c)*t * radius F P t := by
  let R := radius F P
  let G := fun t => F t ^ 2 / R t - 3*c*t
  have rp (x : ℝ) (hx : x ∈ Ioo 0 L) := (h x hx).1.trans_le (h.radial hx).1
  have a : AntitoneOn G (Ioo 0 L) := by
    apply monoNeg
    intro x hx
    obtain ⟨hp,df,_⟩ := h _ hx
    obtain ⟨big,dr,small⟩ := h.radial hx
    change F x ≤ R x at big
    have pos : 0 < R x := rp x hx
    have e (v : ℝ) (hv : v^2 ≤ deriv F x ^ 2 + deriv P x ^ 2) :
        F x * v ≤ c * R x := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq (F x),sq (R x)]
      calc
        _ = F x * (F x * v^2) := by ring
        _ ≤ F x * (c^2 * R x) := by
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hv hp.le).trans (speed x hx)) hp.le
        _ ≤ R x * (c^2 * R x) := by gcongr
        _ = _ := by ring
    have e1 := e (deriv F x) (le_add_of_nonneg_right (sq_nonneg _))
    have e2 := e (-deriv R x) (by rw [neg_sq]; exact small)
    have e3 : F x * (-deriv R x) * F x ≤ c * R x * R x :=
      (mul_le_mul_of_nonneg_right e2 hp.le).trans (by gcongr)
    have d := ((df.hasDerivAt.fun_pow 2).div dr.hasDerivAt pos.ne').sub
      ((hasDerivAt_id' x).const_mul (3*c))
    refine ⟨d.differentiableAt,?_⟩
    have z : deriv G x = _ := d.deriv
    rw [z]
    change (2 * F x ^ (2-1) * deriv F x * R x - F x ^ 2 * deriv R x) / R x ^ 2 - 3*c*1 ≤ 0
    field_simp
    linear_combination 2 * R x * e1 + e3
  have lim : ∀ᶠ x in 𝓝[>] (0:ℝ), G x ≤ F x := by
    filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with x hx
    have px := hx.1
    have pos : 0 < R x := rp x hx
    apply le_trans (sub_le_self _ (show 0 ≤ 3*c*x by positivity))
    exact (div_le_iff₀ pos).mpr (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h.radial hx).1 (h _ hx).1.le)
  have hG : G t ≤ 0 := zeroUpper a lim f0 ht
  exact (div_le_iff₀ (rp t ht)).mp (sub_nonpos.mp hG)

theorem rootBound {a b f u v r c : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (h : f ^ 2 ≤ c * a ^ 2 * b ^ 2) (hy : v + u ^ 2 + (a^2*r/(2*f))^2 ≤ 0) :
    a*r/(2*b) + u/2 + u + v ≤ 1+c/4 := by
  let x := f/(2*a*b)
  let y := a^2*r/(2*f)
  have e : 2*x*y = a*r/(2*b) := by unfold x y; field_simp
  have h1 : x^2 ≤ c/4 := by
    unfold x
    rw [div_pow]
    field_simp
    linarith
  change v + u^2 + y^2 ≤ 0 at hy
  rw [← e]
  linarith [sq_nonneg (x-y),sq_nonneg (u-3/4)]

theorem focus.secondBound (h : focus F P Y L)
    (r0 : Tendsto (radius F P) (𝓝[>] 0) (𝓝 0))
    (bd : ∀ t ∈ Ioo 0 L, F t ^ 2 ≤ c*t*radius F P t)
    (ht : t ∈ Ioo 0 L) :
    Real.sqrt (radius F P t) + Real.sqrt t * (t * Y t) ≤
      2*(1+c/4) * Real.sqrt t := by
  let R := radius F P
  let U := fun t => t*Y t
  let G := fun t => Real.sqrt (R t) + Real.sqrt t * U t - 2*(1+c/4) * Real.sqrt t
  have a : AntitoneOn G (Ioo 0 L) := by
    apply monoNeg
    intro x hx
    obtain ⟨hp,_,_,dy,eq⟩ := h _ hx
    obtain ⟨big,dr,small⟩ := h.radial hx
    have p : 0 < R x := hp.trans_le big
    have sp := Real.sqrt_pos.2 p
    have xp := hx.1
    have sx := Real.sqrt_pos.2 xp
    have est : x^2*deriv Y x + (U x)^2 +
        ((Real.sqrt x)^2*deriv R x/(2*F x))^2 ≤ 0 := by
      rw [Real.sq_sqrt xp.le,div_pow]
      have eq' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) eq
      have e1 := mul_le_mul_of_nonneg_left small (sq_nonneg x)
      unfold U R
      field_simp at eq' ⊢
      linarith
    have xx : F x ^ 2 ≤ c * (Real.sqrt x)^2 * (Real.sqrt (R x))^2 := by
      rw [Real.sq_sqrt xp.le,Real.sq_sqrt p.le]
      exact bd _ hx
    have q := rootBound sx sp hp xx est
    have du := (hasDerivAt_id' x).mul dy.hasDerivAt
    have da := Real.hasDerivAt_sqrt xp.ne'
    have dg := ((dr.hasDerivAt.sqrt p.ne').add (da.mul du)).sub (da.const_mul (2*(1+c/4)))
    refine ⟨dg.differentiableAt,?_⟩
    have e : deriv G x = _ := dg.deriv
    rw [e]
    change deriv R x / (2*Real.sqrt (R x)) + (1/(2*Real.sqrt x)*(x*Y x) +
      Real.sqrt x * (1 * Y x + x*deriv Y x)) - 2*(1+c/4)*(1/(2*Real.sqrt x)) ≤ 0
    apply (mul_le_mul_iff_right₀ sx).mp
    rw [mul_zero]
    unfold U at q
    field_simp at q ⊢
    simp only [Real.sq_sqrt xp.le]
    linarith
  let B := fun t => Real.sqrt (R t) + Real.sqrt t - 2*(1+c/4) * Real.sqrt t
  have zero : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).sqrt
  have lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((r0.sqrt.add zero).sub (zero.const_mul (2*(1+c/4))))
  have q : G t ≤ 0 := by
    apply zeroUpper a _ lim ht
    filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with x hx
    unfold G B
    have e := mul_le_mul_of_nonneg_left (h.cap hx) (Real.sqrt_nonneg x)
    rw [mul_one] at e
    gcongr
  exact sub_nonpos.mp q
end StaticLength
