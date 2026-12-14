module

public import TruthMines.GaussianPeriods.Cyclotomy
public import TruthMines.DeligneEulerSums.Arithmetic
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Actor.Proof
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import TruthMines.Core.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import TruthMines.Core.NumberTheory.Transcendence.Proofs.HoffmanBasis

/-!
# A joint path frame over the Gaussian field

Specialize the two transports, the logarithm of `1-i`, the Tate
period and a finite coefficient field together. The same arrows
will be used for every polynomial in the selected coordinates.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves Drive PadicLogarithms
open MixedTate.Hoffman Arithmetic Actor
open TruthMines.DeligneEulerSums

def fourth : Mark where
  ξ := Units.mk0 _ Complex.I_ne_zero
  small := by simp
  avoid := by
    change Complex.I ≠ 1
    intro h
    have := Complex.I_sq
    rw [h] at this
    norm_num at this
  log := period / 4
  branch := by
    rw [show period / 4 = Real.pi / 2 * Complex.I by unfold period; ring]
    exact Complex.exp_pi_div_two_mul_I

def atI := fourth.path.val

theorem atI_X : atI [false] = period / 4 := fourth.letter_X

theorem shuffle : IsShuffle atI := fourth.traverse.shuffle

def logarithm : LogData gaussian Unit where
  alpha _ := 1 - iota
  mem _ := gaussian.sub_mem (gaussian.one_mem) mem_gaussian
  ell _ := atI [true]
  exp_ell _ := fourth.letter_Y

theorem logarithm_ne : logarithm.alpha () ≠ 1 := by
  intro e
  have he : iota = 0 := sub_eq_self.mp e
  exact Complex.I_ne_zero (congrArg (fun x : qbar => (x:ℂ)) he)

variable {K : IntermediateField ℚ ℂ} {I J : Type}
  [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

theorem arrows_dense {F : IntermediateField ℚ ℂ} [NumberField F] [NumberField K]
    [Drive.Closure] (le : F ≤ K) (d : LoopD.DQual)
    {V : Vertex F I} {W : Vertex F J} (hv : V.Ready False) (cv : Continuous V.gal)
    (hw : W.Ready False) (cw : Continuous W.gal) (s : GK F) :
    ∃ G : Graph, Arrows V s G ∧ Arrows W s G ∧
      (s.val ∈ GK K → ∀ z : K, G.edge z.val z.val) := by
  by_cases hs : s.val ∈ GK K
  · obtain ⟨G, ha, hf⟩ := arrows_field d _ ((hv.sum hw).baseChange le)
      (Vertex.continuous_gal_baseChange (Vertex.continuous_gal_sum cv cw) _) ⟨s.val,hs⟩
    have h : Arrows (V.sum W) s G := ha
    unfold Arrows at h
    rw [Vertex.sum_P, Vertex.sum_galC, ← map_mul] at h
    exact ⟨G, fun i j => h (.inl i) (.inl j), fun i j => h (.inr i) (.inr j), fun _ => hf⟩
  obtain ⟨G,a,b⟩ := arrows_joint V W hv hw cv cw d s
  exact ⟨G,a,b,fun k => (hs k).elim⟩

theorem odd_coefficient {z : ℤ_[2]} (hz : PadicInt.toZModPow 1 z = 1) :
    Multiple 2 (dyadic z - 1) := by
  have h : z - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [RingHom.mem_ker, map_sub, hz, map_one, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rw [← map_one dyadic, ← map_sub, ha, map_mul, map_natCast, Nat.cast_ofNat]

structure Motion {r : Actor associator GausGal false} (k : Shift r)
    (K : IntermediateField ℚ ℂ) (u v : GausGal → Option K → ℂ) : Prop where
  joint : Joint k atI u v
  fixed (s : GausGal) (hs : s.val ∈ GK K) (z : K) :
    u s (some z) = z.val ∧ v s (some z) = z.val
  embed : r.ι = dyadic
  integral (s : GausGal) (w : List Bool) : Multiple 1 (k.D s w)
  odd : ∃ s : GausGal, r.χ s = 1 ∧ Multiple 2 (k.D s [true] - 1)


theorem motion [NumberField K] (hK : Complex.I ∈ K) :
    ∃ (r : Actor associator GausGal false) (k : Shift r)
      (u v : GausGal → Option K → ℂ), Motion k K u v := by
  classical
  let : CurveTopo := CurveTopo.assembled
  let : Curves.Perfect := Curves.Perfect.assembled
  let : FreeLine := FreeLine.assembled
  let : ProGalois := ProGalois.assembled
  let : Drive.Closure := Drive.Closure.assembled
  let : CoverReady False := CoverReadyQual.assembled
  have d : LoopD.DQual := @LoopD.DQual.assembled
  have hd := dense_of_I_mem mem_gaussian
  have le : gaussian ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hK
  obtain ⟨F, -, -, -, hp, hg⟩ :=
    GM.exists_frame logarithm () (fun h => (logarithm_ne h).elim)
  let V := F.vertex 1
  have hv : V.Ready False := CoverReady.ready hd (Cover.unit (GM.line gaussian)) F 1
  have L : LogMatrix logarithm () V := ⟨hp,hg⟩
  let fixed (s : GausGal) (z : K) := if s.val ∈ GK K then z.val else 0
  let u (s : GausGal) : Option K → ℂ := fun i => i.elim (atI [true]) (fixed s)
  let v (s : GausGal) : Option K → ℂ :=
    fun i => i.elim (atI [true] + period * emb (translate V s)) (fixed s)
  have ha : fourth.model.Attached emb char u v false := by
    obtain ⟨g, h5⟩ := five
    obtain ⟨P,hP⟩ := fourth.poles_over mem_gaussian
    let j := algebraMap gaussian ℂ
    let z : poleDomain (poleMap P j) := ⟨1, hP.symm ▸ fourth.base_mem⟩
    refine Middle.ordinary_paths_of_frames false P z ⟨1,map_one j⟩ fourth.model rfl
      fourth.model_A (fourth.loops _ hP z rfl) char char_continuous 1 g (by simp) h5 u v ?_
    intro W n s
    have hw := CoverReady.ready (Q := False) hd (Cover.unit (poleLine P)) W n
    obtain ⟨G,aw,av,hf⟩ :=
      arrows_dense le d hw (W.continuous_gal n) hv (F.continuous_gal 1) s
    obtain ⟨ht,hl⟩ := L.entries av
    refine ⟨G,aw,ht,by simp,?_⟩
    rintro (_|z)
    · exact hl
    · change G.edge (fixed s z) (fixed s z)
      unfold fixed
      split
      · exact hf ‹_› z
      · exact G.zero
  have hh := joint_integral_of_attached ha
  rw [fourth.model_A] at hh
  obtain ⟨r, hr, hc, k, hk, hi⟩ := hh
  refine ⟨r,k,u,v,hk,?_,hr,?_,?_⟩
  · intro s hs z
    simp [u,v,fixed,hs]
  · intro s w
    obtain ⟨a, e⟩ := hi s w
    exact ⟨a,by rw [one_mul, e, hr]; rfl⟩
  obtain ⟨s,hs,hs'⟩ := odd_translation logarithm () rfl
  refine ⟨s, by rwa [hc], ?_⟩
  have h1 : PadicInt.toZModPow 1 (translate V s) = 1 := by
    rw [L.reduction_translate]
    exact hs'
  have e : k.D s [true] = dyadic (translate V s) := by
    obtain ⟨G, -, -, b, aux⟩ := hk s
    have e : k.point atI s [true] = atI [true] + period * emb (translate V s) :=
      G.uniq (b [true]) (aux none)
    have h : k.point atI s [true] - atI [true] = period * k.D s [true] := by
      simpa using k.initial shuffle.nil (k.first s) (w := [true]) (by simp)
    rw [e, add_sub_cancel_left] at h
    exact (mul_left_cancel₀ period_ne h).symm
  rw [e]
  exact odd_coefficient h1

end TruthMines.GaussianPeriods
