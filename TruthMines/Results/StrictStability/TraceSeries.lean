module

public import TruthMines.Results.StrictStability.FilterJets
public import TruthMines.Results.StrictStability.Folding
public import TruthMines.Results.StrictStability.TraceBounds
public import Mathlib.FieldTheory.Galois.Infinite

/-!
Rationality of the filtered trace series. Work first over the algebraic
closure of the rationals. The four-trace recursion is equivariant, and
the multiset of parameters is invariant, so the scalar coefficient descends.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Topology Matrix

attribute [local irreducible] spectrum

def traced (s : ℝ) (w : Word) : ℂ :=
  (spectrum.map (fun e => (runM e.1 (point s e) w).trace ^ 2)).prod

def InRange (s : ℝ) := ∀ e ∈ spectrum, Small e.1 (point s e)

theorem eventually_multiset {ι X : Type} {l : Filter X} {P : ι → X → Prop}
    (m : Multiset ι) (h : ∀ i ∈ m, ∀ᶠ x in l, P i x) : ∀ᶠ x in l, ∀ i ∈ m, P i x := by
  classical
  simpa only [Multiset.mem_toFinset] using
    (eventually_all_finset m.toFinset (l := l) (p := P)).mpr
      (fun i hi => h i (Multiset.mem_toFinset.mp hi))

theorem point_lim (e : Sample) : Tendsto (fun s => point s e) (𝓝 0) (𝓝 0) := by
  have hh : ContinuousAt (fun s => point s e) 0 := by unfold point; fun_prop
  simpa [show point 0 e = 0 by simp [point]] using hh.tendsto

theorem eventually_inRange : ∀ᶠ s in 𝓝 (0:ℝ), InRange s := by
  apply eventually_multiset (P := fun e s => Small e.1 (point s e))
  intro e he
  exact (point_lim e).eventually (eventually_small (spectrum_mem he).1)

theorem point_norm {e : Sample} (he : e ∈ spectrum) {s : ℝ} (hs : 0 ≤ s) :
    ‖point s e‖ = s / 2 := by
  simp [point,(spectrum_mem he).2,hs]

theorem point_ne {e : Sample} (he : e ∈ spectrum) {s : ℝ} (hs : 0 < s) : point s e ≠ 0 :=
  norm_pos_iff.mp (by rw [point_norm he hs.le]; positivity)

theorem traced_ne {s : ℝ} (hr : InRange s) (w : Word) : traced s w ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨e,he,h₀⟩ := Multiset.mem_map.mp h
  exact pow_ne_zero 2 ((hr e he).trace_ne w) h₀

theorem traced_fold {s : ℝ} (hs : 0 < s) (hr : InRange s) (hr' : InRange (s^2))
    (w : Word) (hw : Even w.length) :
    traced s (pad false w) = traced (s^2) w := by
  unfold traced
  conv_rhs => rw [←spectrum_square,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro e he
  let f := replaceRoot (fun x => x^2)
  have he' : f e ∈ spectrum := by
    rw [←spectrum_square]
    exact Multiset.mem_map.mpr ⟨e,he,rfl⟩
  have hpt : point (s^2) (f e) = 2 * point s e ^ 2 := by
    simp [point,f,replaceRoot]
    ring
  have h' := hr' _ he'
  change Small e.1 (point (s^2) (f e)) at h'
  rw [hpt] at h'
  change _ = (runM e.1 (point (s^2) (f e)) w).trace ^ 2
  rw [hpt,(hr _ he).trace_fold (point_ne he hs) h' w hw]

def squareCode {F : Type} [Field F] (K : ℤ) (u : F) (w : Word) : F :=
  codeTrace K u (w++w) + 2 * (2*u)^w.length

theorem squareCode_map {F L : Type} [Field F] [Field L] (f : F →+* L)
    (K : ℤ) (u : F) (w : Word) :
    f (squareCode K u w) = squareCode K (f u) w := by
  simp only [squareCode,map_add,codeTrace_map,map_mul,map_pow,
    show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

theorem Small.trace_square {K : ℤ} {u : ℂ} (h : Small K u) (hu : u ≠ 0)
    (w : Word) : (runM K u w).trace ^ 2 = squareCode K u w := by
  have he : Even (w++w).length := by simp [List.length_append]
  rw [squareCode,←h.trace_code hu _ he,run_append,←h.run_det w]
  simp only [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

def algFactor (s : ℚ) (w : Word) (e : Sample) : AC :=
  squareCode e.1 ((s:AC)/2 * e.2) w

theorem alg_fixed (s : ℚ) (w : Word) :
    ∃ r : ℚ, (r:AC) = (spectrum.map (algFactor s w)).prod := by
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro f
  have he : spectrum.map (replaceRoot f) = spectrum := by
    apply spectrum_stable
    · exact fun _ _ _ _ _ _ h => f.injective h
    · intro x n hx
      rw [←map_pow,hx,map_one]
  rw [map_multiset_prod,Multiset.map_map]
  conv_rhs => rw [←he,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro e _
  change f.toRingEquiv.toRingHom (squareCode e.1 ((s:AC)/2 * e.2) w) =
    squareCode e.1 ((s:AC)/2 * f e.2) w
  rw [squareCode_map,map_mul,map_div₀,map_ratCast]
  simp [show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

theorem traced_rational (s : ℚ) (hs : 0 < (s:ℝ)) (hr : InRange (s:ℝ)) (w : Word) :
    ∃ r : ℚ, (r:ℂ) = traced s w := by
  obtain ⟨r,h⟩ := alg_fixed s w
  refine ⟨r,?_⟩
  rw [←map_ratCast inc,h,map_multiset_prod,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro e he
  change inc.toRingHom (squareCode e.1 _ w) = _
  rw [squareCode_map,(hr e he).trace_square (point_ne he hs)]
  simp [point,show inc 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

end TruthMines.Results.StrictStability
