module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# All-angle Wilson support with different costs on different letters

The residual quaternion need not be unit. Each step subtracts a
real scalar from that quaternion. This leaves all tangent terms
unchanged, so the pivots alone have to be controlled.
-/

@[expose] public section
namespace WilsonPivot
open scoped Quaternion RealInnerProductSpace
noncomputable section

def l (a : ℍ) : ℝ := 1-a.re
def dot (p a : ℍ) : ℝ := l (a*p) - l p - p.re*l a

def Safe (d c : ℝ) : List ℝ → Prop
  | [] => True
  | a :: r => 0 < c+a ∧ Safe d (c - (c^2+d^2)/(c+a)) r

theorem face {a : ℍ} (ha : ‖a‖ = 1) : ‖a-1‖^2 = 2*l a := by
  rw [norm_sub_sq_real, norm_one, ha, Quaternion.inner_def]
  simp [l]
  ring

theorem peel_shift (p b : ℍ) (x : ℝ) :
    l (b*(p-(x : ℍ))) - l (p-(x : ℍ)) = l (b*p)-l p-x*l b := by
  simp [l,mul_sub,Quaternion.mul_coe_eq_smul]
  ring

theorem unitWord (A : List (ℍ × ℝ)) (ha : ∀ a ∈ A, ‖a.1‖ = 1) :
    ‖(A.map Prod.fst).prod‖ = 1 := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, ha _ List.mem_cons_self, one_mul]
    exact ih (fun _ hy => ha _ (List.mem_cons_of_mem _ hy))

theorem pivot {p a b : ℍ} {u : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : 0 < p.re + u) :
    let q : ℍ := p - ((‖p‖^2/(p.re+u) : ℝ) : ℍ)
    dot p a - u*l a + (l (b*q) - l q) ≤ l (a*b*p) - l p := by
  intro q
  have hw := sq_nonneg ((p.re+u)*‖a-1‖ - ‖p‖*‖b-1‖)
  rw [sub_sq, mul_pow, mul_pow, face ha, face hb] at hw
  have hf : ((a-1)*(b-1)*p).re ≤ ‖a-1‖ * ‖b-1‖ * ‖p‖ := by
    rw [← norm_mul, ← norm_mul]
    simpa [Quaternion.inner_def] using real_inner_le_norm ((a-1)*(b-1)*p) 1
  have hu : ((a-1)*(b-1)*p).re ≤ (p.re+u)*l a + ‖p‖^2/(p.re+u)*l b := by
    apply hf.trans
    field_simp
    linarith only [hw]
  simp only [sub_mul,mul_sub,one_mul,mul_one,Quaternion.re_sub,l] at hu
  rw [peel_shift]
  unfold dot l
  linarith only [hu]

theorem transfer {x c d a : ℝ} (he : c ≤ x) (hp : 0 < c+a) :
    c - (c^2+d^2)/(c+a) ≤ x - (x^2+d^2)/(x+a) := by
  have hx : 0 < x+a := by linarith
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr he) (add_nonneg (sq_nonneg a) (sq_nonneg d))]

theorem shift (p a : ℍ) (x : ℝ) : dot (p - (x : ℍ)) a = dot p a := by
  simp [dot,l,mul_sub,Quaternion.mul_coe_eq_smul]
  ring

theorem imag (p : ℍ) (x : ℝ) :
    ‖p-(x : ℍ)‖^2 - (p-(x : ℍ)).re^2 = ‖p‖^2 - p.re^2 := by
  rw [norm_sub_sq_real, Quaternion.inner_def]
  simp [sq_abs]
  ring

theorem word (A : List (ℍ × ℝ)) {p : ℍ} {c d : ℝ}
    (ha : ∀ a ∈ A, ‖a.1‖ = 1)
    (hs : Safe d c (A.map Prod.snd)) (hc : c ≤ p.re) (hd : ‖p‖^2 - p.re^2 ≤ d^2) :
    (A.map (fun z => dot p z.1 - z.2*l z.1)).sum ≤
    l ((A.map Prod.fst).prod*p) - l p := by
  induction A generalizing c p with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, Safe] at hs
    let x := ‖p‖^2/(p.re+a.2)
    have hp : 0 < p.re+a.2 := by linarith [hs.1]
    have hq : c-(c^2+d^2)/(c+a.2) ≤ (p-(x : ℍ)).re := by
      rw [Quaternion.re_sub, Quaternion.re_coe]
      refine (transfer (d := d) hc hs.1).trans
        (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hp.le) _)
      linarith
    have hh := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) hs.2 hq
      (by rw [imag]; exact hd)
    simp only [shift] at hh
    have hb := unitWord A (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (add_le_add_right hh _).trans
      (pivot (ha a List.mem_cons_self) hb hp)

theorem support (A : List (ℍ × ℝ)) {p : ℍ} {d : ℝ}
    (ha : ∀ a ∈ A, ‖a.1‖ = 1) (hp : ‖p‖ = 1)
    (hd : ‖p-1‖ ≤ d) (hs : Safe d (1-d^2/2) (A.map Prod.snd)) :
    (A.map (fun z => dot p z.1 - z.2*l z.1)).sum ≤
    l ((A.map Prod.fst).prod*p) - l p := by
  have t : ‖p-1‖^2 ≤ d^2 := pow_le_pow_left₀ (norm_nonneg _) hd _
  rw [face hp,l] at t
  apply word A ha hs
  · linarith
  · rw [hp]
    nlinarith [sq_nonneg (p.re-1)]

/-- A true entry indicates a letter integrated in the small chart. -/
def test (base r high low : ℝ) (i j k l : Bool) : Prop :=
  let d := base + [i,j,k,l].count true * r
  Safe d (1-d^2/2) ([i,j,k,l].map (fun u => if u then high else low))

theorem small (i j k l : Bool) : test 0.021 0.05 0.42 0.05 i j k l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [test,Safe,List.count_cons]

theorem middle (i j k l : Bool) : test 0.021 0.08 0.42 0.1 i j k l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [test,Safe,List.count_cons]

theorem flat (i j k l : Bool) : test 0 0.09 0.45 0.1 i j k l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [test,Safe,List.count_cons]

end
end WilsonPivot
