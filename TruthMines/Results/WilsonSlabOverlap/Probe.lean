module

public import TruthMines.Results.WilsonSlabOverlap.Heights

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion

variable {n N : ℕ}

def bottom (o : Plane) (z : Site n) (i : Tests N) : Edge n := (sample o z i,o.a)

def probe (o : Plane) (z : Site n) (N : ℕ) (U : Field n) (i : Tests N) :=
  rot (line U z o.d (height i)) (imag (square U (sample o z i) o.a o.c))

theorem continuous_probe (o : Plane) (z : Site n) (N : ℕ) : Continuous (probe o z N) := by
  refine continuous_pi fun i => ?_
  have h : Continuous (fun U : Field n => square U (sample o z i) o.a o.c) := by
    unfold square pathTwo
    fun_prop
  apply continuous_rot.comp (f:=fun U : Field n =>
    (line U z o.d (height i),imag (square U (sample o z i) o.a o.c)))
  exact (continuous_line _ _ _).prodMk (Quaternion.continuous_im.comp (continuous_quat.comp h))

theorem probe_imag (o : Plane) (z : Site n) (U : Field n) (i : Tests N) :
    (probe o z N U i).re = 0 := by simp [probe,imag]

theorem probe_refresh (o : Plane) (z : Site n) (N : ℕ) (U W : Field n) :
    probe o z N (refresh U W) = probe o z N U := by
  funext i
  rw [probe,line_refresh U W z o.hd,square_refresh U W _ o.ha o.hc,probe]

theorem probe_same (o : Plane) (z : Site n) (i : Tests N) {U W : Field n}
    (hl : ∀ k, U (reach z o.d k,o.d) = W (reach z o.d k,o.d))
    (hs : ∀ x : Site n, x o.d = sample o z i o.d → ∀ a, U (x,a) = W (x,a)) :
    probe o z N U i = probe o z N W i := by
  simp only [probe,line_congr (k:=height i) (fun l _ => hl l),square,pathTwo,
    hs _ rfl,hs _ (shift_other _ o.hda.symm),hs _ (shift_other _ o.hdc.symm)]

variable [NeZero n]

theorem probe_congr (o : Plane) (z : Site n) {U W : Field n}
    (h : ∀ x : Site n, x 0 = z 0 → width o z x ≤ 1 → ∀ a, U (x,a) = W (x,a)) :
    probe o z N U = probe o z N W := by
  funext i
  have hl : line U z o.d (height i) = line W z o.d (height i) := by
    apply line_congr
    intro l _
    exact h _ (reach_other _ o.hd.ne' _) (by simp [width_column]) _
  let x := sample o z i
  have he : x 0 = z 0 := sample_time ..
  have hf : width o z x = 0 := sample_width ..
  have hs (a) (ha : 0 < a) := h (shiftSite x a) ((shift_other x ha.ne').trans he)
    ((width_shift o z x a).trans (by rw [hf]))
  change rot _ (imag (square U x o.a o.c)) = rot _ (imag (square W x o.a o.c))
  simp only [hl,square,pathTwo,h x he (by omega),hs o.a o.ha,hs o.c o.hc]

/-- With the chosen bottom link deleted, the remaining two factors
are fixed on its single-link fibre. -/
theorem probe_factor (hn : 6*N+4 ≤ n) (o : Plane) (z : Site n) (j : Fin N) (s : Bool)
    (U : Field n) : ∃ p r : G, ∀ W, Off {bottom o z (j,s)} W U →
      probe o z N W (j,s) = (quat (p * W (bottom o z (j,s)) * r)).im ∧
      probe o z N W (j,!s) = probe o z N U (j,!s) := by
  let x := sample o z (j,s)
  let p := line U z o.d (height (j,s))
  let r := U (shiftSite x o.a,o.c) * (pathTwo U x o.c o.a)⁻¹ * p⁻¹
  refine ⟨p,r,fun W h => ?_⟩
  have hw (k) := h (reach z o.d k,o.d) (by simp [bottom,o.hda])
  constructor
  · have hl : line W z o.d (height (j,s)) = p := line_congr fun k _ => hw k
    have hc (y : Site n) := h (y,o.c) (by simp [bottom,o.hac.ne'])
    have ha := h (shiftSite x o.c,o.a) (by
      rw [Finset.mem_singleton]
      exact fun he => shift_ne (by omega) x o.c (congrArg Prod.fst he))
    change rot _ (imag (square W x o.a o.c)) = imag _
    rw [hl,← imag_wrap]
    congr 1
    unfold wrap square r pathTwo
    rw [hc,hc,ha]
    change p * (W (x,o.a) * _ * _) * p⁻¹ = p * W (x,o.a) * _
    group
  · refine probe_same o z _ hw fun y hy a => h _ ?_
    rw [Finset.mem_singleton]
    intro he
    have he' : y = x := congrArg Prod.fst he
    have h₁ : sample o z (j,s) o.d = sample o z (j,!s) o.d := (congrFun he'.symm o.d).trans hy
    have h₂ : (j,s) = (j,!s) := sample_separation hn o z (by rw [h₁,axis_self]; omega)
    simp at h₂

end TruthMines.Results.WilsonSlabOverlap
