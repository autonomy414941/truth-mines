module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongEndpointPrimitives
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Exact finite-width endpoint energy identity

On any physical interval, opposite translation pulses localize the mixed
wave duality without changing the four endpoint strips. Each contains a
fixed physical endpoint factor, not an unverified limit of quadratic norms.
The finite identity precedes every coefficient or endpoint limit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise stiffness decomposition into the centered pairing on truncated
data and precisely two physical endpoint strips, including signs. -/
theorem stiffness_edge_strips {a b h : ℝ} (hh : 0 < h) (hs : h ≤ b-a)
    (A : ℝ → Form E) (x : ℝ → E) (xa xb : E) (r : ℝ) :
    let X := (Ioc a b).indicator x
    A r (X r) (waveJump h (holdWaveEndpoints a b x xa xb) r) =
      A r (X r) (waveJump h X r) +
        (Ioc (b-h) b).indicator (fun q => A q (x q) xb) r -
        (Ioc a (a+h)).indicator (fun q => A q (x q) xa) r := by
  dsimp only
  by_cases ri : r ∈ Ioc a b
  · have id := holdEndpoint_diff_on_slab hh ri x xa xb
    change waveJump h (holdWaveEndpoints a b x xa xb) r =
      waveJump h ((Ioc a b).indicator x) r + _ - _ at id
    rw [id,map_sub,map_add,indicator_of_mem ri]
    have right : b < r+h ↔ b-h < r := by constructor <;> intro e <;> linarith
    have left : r-h ≤ a ↔ r ≤ a+h := by constructor <;> intro e <;> linarith
    by_cases j : b < r+h <;> by_cases k : r-h ≤ a
    all_goals simp [j,k,Set.indicator,Set.mem_Ioc,ri.1,ri.2,←right,←left]
  · have rb : r ∉ Ioc (b-h) b := fun hr => ri ⟨by linarith [hr.1],hr.2⟩
    have ra : r ∉ Ioc a (a+h) := fun hr => ri ⟨hr.1,by linarith [hr.2]⟩
    rw [indicator_of_notMem ri,indicator_of_notMem rb,indicator_of_notMem ra]
    simp

/-- At the two momentum edges it is the fixed value of the held momentum
paired against a translated physical velocity, and not an unknown quadratic
trace taken along an exceptional sequence. -/
theorem momentum_edge_strips {a b h : ℝ} (hh : 0 < h) (hs : h ≤ b-a)
    (M : ℝ → Form E) (v p : ℝ → E) (pa pb : E)
    (pair : ∀ r ∈ Ioc a b, ∀ z, inner ℝ (p r) z = M r (v r) z) (r : ℝ) :
    let W := (Ioc a b).indicator v
    inner ℝ (holdWaveEndpoints a b p pa pb r) (waveJump h W r) =
      M r (W r) (waveJump h W r) +
        (Ioc (a-h) a).indicator (fun q => inner ℝ pa (v (q+h))) r -
        (Ioc b (b+h)).indicator (fun q => inner ℝ pb (v (q-h))) r := by
  dsimp only
  by_cases l : r ≤ a
  · have hi : r ∉ Ioc a b := fun hr => (not_lt_of_ge l) hr.1
    have ou : r ∉ Ioc b (b+h) := fun hr => by linarith [hr.1]
    have el := zeroSlab_diff_left hh hs l v
    change waveJump h ((Ioc a b).indicator v) r = _ at el
    rw [show holdWaveEndpoints a b p pa pb r = pa by simp [holdWaveEndpoints,l],el,
      indicator_of_notMem hi,indicator_of_notMem ou]
    by_cases q : r ∈ Ioc (a-h) a <;> simp [q]
  · by_cases k : r ≤ b
    · have hi : r ∈ Ioc a b := ⟨lt_of_not_ge l,k⟩
      have ll : r ∉ Ioc (a-h) a := fun hr => l hr.2
      have rr : r ∉ Ioc b (b+h) := fun hr => (not_lt_of_ge k) hr.1
      rw [show holdWaveEndpoints a b p pa pb r = p r by simp [holdWaveEndpoints,l,k],
        indicator_of_mem hi,indicator_of_notMem ll,indicator_of_notMem rr,pair r hi]
      simp
    · have hi : r ∉ Ioc a b := fun hr => k hr.2
      have ll : r ∉ Ioc (a-h) a := fun hr => l hr.2
      have er := zeroSlab_diff_right hh hs (lt_of_not_ge k) v
      change waveJump h ((Ioc a b).indicator v) r = _ at er
      rw [show holdWaveEndpoints a b p pa pb r = pb by simp [holdWaveEndpoints,l,k],er,
        indicator_of_notMem hi,indicator_of_notMem ll,inner_neg_right]
      by_cases q : r ∈ Ioc b (b+h) <;> simp [q]
end

section
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact centered mixed wave identity on an arbitrary interval. No
vanishing endpoint data and no strong norm continuity at the endpoints are
needed. The opposite distant translates are compact genuine primitives. -/
theorem held_finite_mixed_pair {a b : ℝ} (hab : a ≤ b) (J : V →L[ℝ] H)
    (x d : ℝ → V) (v p : ℝ → H) (xa xb : V) (pa pb : H)
    (xm : AEStronglyMeasurable ((Ioc a b).indicator x) (volume : Measure ℝ))
    (pm : AEStronglyMeasurable ((Ioc a b).indicator p) (volume : Measure ℝ))
    (xbnd : ∃ C : ℝ, ‖xa‖ ≤ C ∧ ‖xb‖ ≤ C ∧ ∀ r ∈ Ioc a b, ‖x r‖ ≤ C)
    (pbnd : ∃ C : ℝ, ‖pa‖ ≤ C ∧ ‖pb‖ ≤ C ∧ ∀ r ∈ Ioc a b, ‖p r‖ ≤ C)
    (dm : MemLp ((Ioc a b).indicator d) 2 (volume : Measure ℝ))
    (vm : MemLp ((Ioc a b).indicator v) 2 (volume : Measure ℝ))
    (ix : ∀ r z : ℝ, J (holdWaveEndpoints a b x xa xb z - holdWaveEndpoints a b x xa xb r) =
      ∫ q in r..z, (Ioc a b).indicator v q)
    (ip : ∀ r z : ℝ, J.adjoint (holdWaveEndpoints a b p pa pb z - holdWaveEndpoints a b p pa pb r) =
      ∫ q in r..z, (Ioc a b).indicator d q)
    (h : ℝ) (hh : 0 ≤ h) (h1 : h ≤ 1) :
    (∫ r : ℝ, inner ℝ ((Ioc a b).indicator d r)
      (h⁻¹ • waveJump h (holdWaveEndpoints a b x xa xb) r)) +
    (∫ r : ℝ, inner ℝ (holdWaveEndpoints a b p pa pb r)
      (h⁻¹ • waveJump h ((Ioc a b).indicator v) r)) = 0 := by
  let L := b-a+3
  have long : b-a+2 < L := by dsimp [L]; linarith
  let X := holdWaveEndpoints a b x xa xb
  let P := holdWaveEndpoints a b p pa pb
  let D := (Ioc a b).indicator d
  let W := (Ioc a b).indicator v
  obtain ⟨C,hxa,hxb,hx⟩ := xbnd
  obtain ⟨B,hpa,hpb,hp⟩ := pbnd
  have Xp : MemLp (fun r : ℝ => X r-X (r-L)) 2 (volume : Measure ℝ) := by
    simpa only [sub_eq_add_neg] using translated_held_memLp hab xm xa xb C hxa hxb hx (-L)
  have Pp := translated_held_memLp hab pm pa pb B hpa hpb hp L
  have Dp := dm.sub (dm.comp_measurePreserving (measurePreserving_add_right volume L))
  have Wp : MemLp (fun r : ℝ => W r-W (r-L)) 2 (volume : Measure ℝ) := by
    refine (vm.sub (vm.comp_measurePreserving (measurePreserving_add_right volume (-L)))).ae_eq
      (.of_forall (fun r => ?_))
    change W r-W (r+(-L)) = W r-W (r-L)
    rw [sub_eq_add_neg r L]
  have di := integrable_of_truncated_memLp dm
  have vi := integrable_of_truncated_memLp vm
  have c := raw_finite_mixed_pair J Xp Dp Wp Pp
    (fun k => .of_forall fun r =>
      translatedDifference_primitive J.adjoint P D di ip L r (r+k))
    (fun k => .of_forall fun r => by
      simpa only [sub_eq_add_neg] using translatedDifference_primitive J X W vi ix (-L) r (r+k)) h
  have e₁ : (∫ r : ℝ, inner ℝ (D r - D (r+L))
      (h⁻¹ • waveJump h (fun q => X q-X (q-L)) r)) =
      ∫ r : ℝ, inner ℝ (D r) (h⁻¹ • waveJump h X r) := by
    apply integral_congr_ae
    filter_upwards with r
    simp only [real_inner_smul_right]
    rw [separated_rate_pair hab hh h1 long x d xa xb]
  have e₂ : (∫ r : ℝ, inner ℝ (P r-P (r+L)) (h⁻¹ • waveJump h (fun q => W q-W (q-L)) r)) =
      ∫ r : ℝ, inner ℝ (P r-pb) (h⁻¹ • waveJump h W r) := by
    apply integral_congr_ae
    filter_upwards with r
    simp only [real_inner_smul_right]
    rw [separated_momentum_pair hab hh h1 long p v pa pb]
  change (∫ r : ℝ, inner ℝ (D r-D (r+L)) (h⁻¹ • waveJump h (fun q => X q-X (q-L)) r)) +
    (∫ r : ℝ, inner ℝ (P r-P (r+L)) (h⁻¹ • waveJump h (fun q => W q-W (q-L)) r)) = 0 at c
  rw [e₁,e₂] at c
  have Iw := integrable_centered_jump W vi h
  have pm' : AEStronglyMeasurable P (volume : Measure ℝ) := held_aestronglyMeasurable hab pm pa pb
  have bP (r : ℝ) : ‖P r‖ ≤ B := by
    by_cases l : r ≤ a
    · simpa [P,holdWaveEndpoints,l] using hpa
    by_cases k : r ≤ b
    · simpa [P,holdWaveEndpoints,l,k] using hp r ⟨lt_of_not_ge l,k⟩
    · simpa [P,holdWaveEndpoints,l,k] using hpb
  have iP : Integrable (fun r : ℝ => inner ℝ (P r) (h⁻¹ • waveJump h W r)) :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).integrable_of_bilin_of_bdd_left B pm' (.of_forall bP) Iw
  have iC : Integrable (fun r => inner ℝ pb (h⁻¹ • waveJump h W r)) := (innerSL ℝ pb).integrable_comp Iw
  have const0 : (∫ r : ℝ, inner ℝ pb (h⁻¹ • waveJump h W r)) = 0 := by
    simp only [real_inner_smul_right]
    rw [integral_const_mul,show (∫ r : ℝ, inner ℝ pb (waveJump h W r)) = 0 from
      centered_const_pair_zero W vi pb h,mul_zero]
  simp only [inner_sub_left] at c
  rw [integral_sub iP iC,const0,sub_zero] at c
  exact c
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
/-- Centered differences of genuinely square-integrable zero extensions. -/
theorem waveJump_memLp (x : ℝ → E) (hx : MemLp x 2 (volume : Measure ℝ)) (h : ℝ) :
    MemLp (waveJump h x) 2 (volume : Measure ℝ) := by
  refine ((hx.comp_measurePreserving (measurePreserving_add_right volume h)).sub
    (hx.comp_measurePreserving (measurePreserving_add_right volume (-h)))).ae_eq
      (.of_forall (fun r => ?_))
  change x (r+h)-x (r+(-h)) = x (r+h)-x (r-h)
  rw [sub_eq_add_neg r h]

/-- The centered difference of the endpoint-held trajectory is square
integrable even though the held trajectory itself need not lie in L². -/
theorem waveJump_held_memLp {a b : ℝ} (hab : a ≤ b) (x : ℝ → E) (xa xb : E)
    (xm : AEStronglyMeasurable ((Ioc a b).indicator x) (volume : Measure ℝ))
    (bound : ∃ C : ℝ, ‖xa‖ ≤ C ∧ ‖xb‖ ≤ C ∧ ∀ r ∈ Ioc a b, ‖x r‖ ≤ C) (h : ℝ) :
    MemLp (waveJump h (holdWaveEndpoints a b x xa xb)) 2 (volume : Measure ℝ) := by
  let X := holdWaveEndpoints a b x xa xb
  obtain ⟨C,ha,hb,hx⟩ := bound
  have mm := translated_held_memLp hab xm xa xb C ha hb hx (-h)
  have mp := translated_held_memLp hab xm xa xb C ha hb hx h
  refine (mm.sub mp).ae_eq (.of_forall (fun r => ?_))
  change (X r-X (r+(-h)))-(X r-X (r+h)) = X (r+h)-X (r-h)
  rw [sub_eq_add_neg r h]
  abel

/-- A translated edge test has precisely the interval integral of the inward
velocity. These formulas also fix the normalization of the two edges. -/
theorem left_shifted_strip_integral (g : ℝ → ℝ) (a h : ℝ) (hh : 0 ≤ h) :
    (∫ r : ℝ, (Ioc (a-h) a).indicator (fun z => g (z+h)) r) =
      ∫ r in a..a+h, g r := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (show a-h ≤ a by linarith),
    intervalIntegral.integral_comp_add_right,sub_add_cancel]
theorem right_shifted_strip_integral (g : ℝ → ℝ) (b h : ℝ) (hh : 0 ≤ h) :
    (∫ r : ℝ, (Ioc b (b+h)).indicator (fun z => g (z-h)) r) =
      ∫ r in b-h..b, g r := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (show b≤b+h by linarith),
    intervalIntegral.integral_comp_sub_right,add_sub_cancel_right]
end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem continuous_integrable_indicator {l r : ℝ} (lr : l ≤ r) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable ((Ioc l r).indicator g) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le lr).mp (hg.intervalIntegrable l r))

omit [CompleteSpace V] [CompleteSpace H] in
/-- Exact finite-width physical energy equation; the unscaled endpoint
averages have one fixed physical factor. Coefficient derivatives and strong
endpoint continuity play no role in this exact algebraic identity. -/
theorem finite_physical_strips {a b h : ℝ} (hh : 0 < h) (hs : h ≤ b-a)
    (J : V →L[ℝ] H) (A : ℝ → Form V) (M : ℝ → Form H)
    (cA cM : ℝ) (bA : ∀ r, ‖A r‖ ≤ cA) (bM : ∀ r, ‖M r‖ ≤ cM)
    (ma : AEStronglyMeasurable A (volume : Measure ℝ))
    (mm : AEStronglyMeasurable M (volume : Measure ℝ))
    (x d : ℝ → V) (w p q : ℝ → H) (xa xb : V) (pa pb : H)
    (x2 : MemLp ((Ioc a b).indicator x) 2 (volume : Measure ℝ))
    (w2 : MemLp ((Ioc a b).indicator w) 2 (volume : Measure ℝ))
    (q2 : MemLp ((Ioc a b).indicator q) 2 (volume : Measure ℝ))
    (xbnd : ∃ C : ℝ, ‖xa‖ ≤ C ∧ ‖xb‖ ≤ C ∧ ∀ r ∈ Ioc a b, ‖x r‖ ≤ C)
    (dp : ∀ r ∈ Ioc a b, ∀ z, inner ℝ (d r) z = inner ℝ (q r) (J z) - A r (x r) z)
    (pp : ∀ r ∈ Ioc a b, ∀ z, inner ℝ (p r) z = M r (w r) z)
    (al : Continuous fun r => A r (x r) xa) (ar : Continuous fun r => A r (x r) xb)
    (ml : Continuous fun r => inner ℝ pa (w r)) (mr : Continuous fun r => inner ℝ pb (w r))
    (mixed : (∫ r : ℝ, inner ℝ ((Ioc a b).indicator d r)
        (h⁻¹ • waveJump h (holdWaveEndpoints a b x xa xb) r)) +
      (∫ r : ℝ, inner ℝ (holdWaveEndpoints a b p pa pb r)
        (h⁻¹ • waveJump h ((Ioc a b).indicator w) r)) = 0) :
    ((∫ r in b-h..b, A r (x r) xb) + (∫ r in b-h..b, inner ℝ pb (w r))) -
      ((∫ r in a..a+h, A r (x r) xa) + (∫ r in a..a+h, inner ℝ pa (w r))) =
      (∫ r, inner ℝ ((Ioc a b).indicator q r) (J (waveJump h (holdWaveEndpoints a b x xa xb) r))) -
      (∫ r, A r ((Ioc a b).indicator x r) (waveJump h ((Ioc a b).indicator x) r)) +
      (∫ r, M r ((Ioc a b).indicator w r) (waveJump h ((Ioc a b).indicator w) r)) := by
  let I := Ioc a b
  let X := holdWaveEndpoints a b x xa xb
  let P := holdWaveEndpoints a b p pa pb
  let X₀ := I.indicator x
  let W := I.indicator w
  let D := I.indicator d
  let Q := I.indicator q
  let F (r : ℝ) := inner ℝ (Q r) (J (waveJump h X r))
  let K (r : ℝ) := A r (X₀ r) (waveJump h X₀ r)
  let N (r : ℝ) := M r (W r) (waveJump h W r)
  let Sa := (Ioc a (a+h)).indicator (fun t => A t (x t) xa)
  let Sb := (Ioc (b-h) b).indicator (fun t => A t (x t) xb)
  let Ma := (Ioc (a-h) a).indicator (fun t => inner ℝ pa (w (t+h)))
  let Mb := (Ioc b (b+h)).indicator (fun t => inner ℝ pb (w (t-h)))
  have j2 : MemLp (fun r => J (waveJump h X r)) 2 (volume : Measure ℝ) :=
    J.comp_memLp' (waveJump_held_memLp (by linarith) x xa xb x2.aestronglyMeasurable xbnd h)
  have iF : Integrable F := by
    apply (q2.norm.integrable_mul j2.norm).mono' (q2.aestronglyMeasurable.inner j2.aestronglyMeasurable)
    exact .of_forall (fun r => norm_inner_le_norm _ _)
  have iK : Integrable K := bounded_time_form_integrable ma bA x2 (waveJump_memLp X₀ x2 h)
  have iN : Integrable N := bounded_time_form_integrable mm bM w2 (waveJump_memLp W w2 h)
  have iSa : Integrable Sa := continuous_integrable_indicator (by linarith) al
  have iSb : Integrable Sb := continuous_integrable_indicator (by linarith) ar
  have iMa : Integrable Ma := continuous_integrable_indicator (by linarith)
    (ml.comp (continuous_id.add continuous_const))
  have iMb : Integrable Mb := continuous_integrable_indicator (by linarith)
    (mr.comp (continuous_id.sub continuous_const))
  have dl (r : ℝ) : inner ℝ (D r) (waveJump h X r) = F r - A r (X₀ r) (waveJump h X r) := by
    by_cases v : r ∈ I
    · simpa only [D,Q,F,X₀,indicator_of_mem v] using dp r v (waveJump h X r)
    · simp [D,Q,F,X₀,indicator_of_notMem v]
  have ld : (∫ r : ℝ, inner ℝ (D r) (waveJump h X r)) =
      (∫ r, F r) - ((∫ r, K r) + (∫ r, Sb r) - (∫ r, Sa r)) := by
    have iKS : Integrable (fun r => K r+Sb r) := iK.add iSb
    have iKSS : Integrable (fun r => K r+Sb r-Sa r) := iKS.sub iSa
    rw [←integral_add iK iSb,←integral_sub iKS iSa,←integral_sub iF iKSS]
    apply integral_congr_ae
    filter_upwards with r
    change inner ℝ (D r) (waveJump h X r) = F r-(K r+Sb r-Sa r)
    rw [dl]
    exact congrArg (fun y => F r-y) (stiffness_edge_strips hh hs A x xa xb r)
  have lm : (∫ r : ℝ, inner ℝ (P r) (waveJump h W r)) =
      (∫ r, N r) + (∫ r, Ma r) - ∫ r, Mb r := by
    have iNM : Integrable (fun r => N r+Ma r) := iN.add iMa
    rw [←integral_add iN iMa,←integral_sub iNM iMb]
    apply integral_congr_ae
    exact .of_forall (fun r => momentum_edge_strips hh hs M w p pa pb pp r)
  have mx : h⁻¹*((∫ r : ℝ, inner ℝ (D r) (waveJump h X r))+
      (∫ r : ℝ, inner ℝ (P r) (waveJump h W r)))=0 := by
    rw [mul_add]
    simpa only [real_inner_smul_right,integral_const_mul] using mixed
  have z := (mul_eq_zero.mp mx).resolve_left (inv_ne_zero hh.ne')
  have sva : (∫ r, Sa r) = ∫ r in a..a+h, A r (x r) xa := by
    dsimp only [Sa]
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (show a≤a+h by linarith)]
  have svb : (∫ r, Sb r) = ∫ r in b-h..b, A r (x r) xb := by
    dsimp only [Sb]
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (show b-h≤b by linarith)]
  have mva : (∫ r, Ma r) = ∫ r in a..a+h, inner ℝ pa (w r) := left_shifted_strip_integral (fun r => inner ℝ pa (w r)) a h hh.le
  have mvb : (∫ r, Mb r) = ∫ r in b-h..b, inner ℝ pb (w r) := right_shifted_strip_integral (fun r => inner ℝ pb (w r)) b h hh.le
  rw [ld,lm,sva,svb,mva,mvb] at z
  change _= (∫ r, F r) - (∫ r, K r) + ∫ r, N r
  linarith
end

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
