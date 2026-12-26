module

public import TruthMines.Results.MorreyFlatRowSupport.ForestTransport
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A common zero or two opposite common signs produce one actual admissible
merge, with at most two additional plane leaves. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport
namespace ForestNode

open Filter Topology
variable {P K : Set Row} {b : Row}

def Mergeable (x y : ForestNode P K b) : Prop :=
  ∃ u : ForestNode P K b, u.value = x.value + y.value ∧ u.μ = x.μ+y.μ ∧
    u.n = x.n+y.n ∧ u.k ≤ x.k+y.k+2

theorem mergeable_at_anchor (hP : Convex ℝ P) (hK : Convex ℝ K) (ho : IsOpen K)
    (hb : b ∈ P) (x y : ForestNode P K b) (hz : x.value y.q = 0) : Mergeable x y := by
  have hx : area (x.p-b) (x.q-y.q) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (ne_of_gt x.hw)
  obtain ⟨m,hm,hy⟩ := ((eventually_gt_atTop x.w).and
    (eventually_correctionRow ho y.hq x.w x.q)).exists
  let u := dilute hP hK hb x y.q m hm hx hy
  obtain ⟨ou,on,oc,_,uq,_,uv⟩ := dilute_data hP hK hb x y.q m hm hx hy
  change u.μ = x.μ at ou
  change u.n = x.n at on
  change u.k = x.k+1 at oc
  change u.q = y.q at uq
  change u.value = x.value at uv
  have eq : (rows u.p u.q - rows y.p y.q).det = 0 := by
    rw [uq,rows_sub_rows,← area_eq_det]
    simp [area]
  refine ⟨merge hP hK u y eq,?_,by simp [merge,ou],by simp [merge,on],?_⟩
  · funext z
    rw [value_add_of_rankOne,show u.value z = x.value z from congrFun uv _]
    rfl
  · dsimp [merge]; omega

theorem mergeable_crossing (hP : Convex ℝ P) (hK : Convex ℝ K) (ho : IsOpen K)
    (hb : b ∈ P) (x y : ForestNode P K b) {s t : Row} (hs : s ∈ K) (ht : t ∈ K)
    (hxs : 0 < x.value s) (hys : 0 < y.value s) (hxt : x.value t < 0) (hyt : y.value t < 0) :
    Mergeable x y := by
  obtain ⟨i,hi,hiz⟩ := crossingParameter hxs hxt
  obtain ⟨j,hj,hjz⟩ := crossingParameter hys hyt
  let a := chordPoint s t i
  let c := chordPoint s t j
  have ha : a ∈ K := hK hs ht (sub_nonneg.mpr hi.2.le) hi.1.le (by ring)
  have hc : c ∈ K := hK hs ht (sub_nonneg.mpr hj.2.le) hj.1.le (by ring)
  have hx₀ : area (x.p-b) (x.q-a) = 0 :=
    (mul_eq_zero.mp hiz).resolve_left (ne_of_gt x.hw)
  have hy₀ : area (y.p-b) (y.q-c) = 0 :=
    (mul_eq_zero.mp hjz).resolve_left (ne_of_gt y.hw)
  let u := x.w * area (x.p-b) (t-s)
  let v := y.w * area (y.p-b) (t-s)
  have hu : 0 < u := by
    change 0 < x.w * area (x.p-b) (t-s)
    rw [← lineValue_diff b x.w x.p x.q s t]
    exact sub_pos.mpr (hxt.trans hxs)
  have hv : 0 < v := by
    change 0 < y.w * area (y.p-b) (t-s)
    rw [← lineValue_diff b y.w y.p y.q s t]
    exact sub_pos.mpr (hyt.trans hys)
  have tu : Tendsto (fun M : ℝ => M*u) atTop atTop := tendsto_id.atTop_mul_const hu
  have tv : Tendsto (fun M : ℝ => M*v) atTop atTop := tendsto_id.atTop_mul_const hv
  have e₁ : ∀ᶠ M : ℝ in atTop, x.w < M*u := tu (eventually_gt_atTop x.w)
  have e₂ : ∀ᶠ M : ℝ in atTop, y.w < M*v := tv (eventually_gt_atTop y.w)
  have e₃ : ∀ᶠ M : ℝ in atTop, correctionRow x.w (M*u) x.q a ∈ K :=
    tu (eventually_correctionRow ho ha x.w x.q)
  have e₄ : ∀ᶠ M : ℝ in atTop, correctionRow y.w (M*v) y.q c ∈ K :=
    tv (eventually_correctionRow ho hc y.w y.q)
  obtain ⟨M,hM,hm,hm',ha',hc'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (e₁.and (e₂.and (e₃.and e₄)))).exists
  let X := dilute hP hK hb x a (M*u) hm hx₀ ha'
  let Y := dilute hP hK hb y c (M*v) hm' hy₀ hc'
  obtain ⟨Xμ,Xn,Xk,_,Xq,Xp,Xval⟩ := dilute_data hP hK hb x a (M*u) hm hx₀ ha'
  obtain ⟨Yμ,Yn,Yk,_,Yq,Yp,Yval⟩ := dilute_data hP hK hb y c (M*v) hm' hy₀ hc'
  have sing : (rows X.p X.q - rows Y.p Y.q).det = 0 := by
    change X.p = _ at Xp
    change X.q = _ at Xq
    change Y.p = _ at Yp
    change Y.q = _ at Yq
    rw [Xp,Xq,Yp,Yq]
    exact singular_transported_crossings b x.p y.p s t x.w y.w i j M
      (ne_of_gt hM) (ne_of_gt hu) (ne_of_gt hv)
  refine ⟨merge hP hK X Y sing,?_,?_,?_,?_⟩
  · funext z
    rw [value_add_of_rankOne,show X.value z = x.value z from congrFun Xval _,
      show Y.value z = y.value z from congrFun Yval _]
    rfl
  · exact congrArg₂ (·+·) Xμ Yμ
  · exact congrArg₂ (·+·) Xn Yn
  · change X.k+Y.k ≤ _
    change X.k = _ at Xk
    change Y.k = _ at Yk
    rw [Xk,Yk]
    omega

end ForestNode
end TruthMines.Results.MorreyFlatRowSupport
end
