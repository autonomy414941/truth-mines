module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.GhostInequality
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.MomentBounds

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : FiniteMod R)
variable (hb : ∀ n, 0 < (X.rank n:ℝ))
variable (hu : SubexpUpper (normalized (bettiSeq X) 1))
variable (A : RateMean (envelope (bettiSeq X) 1) 1)
abbrev averaged (F : LengthTheory R) := averagedTheory X hb one_pos hu A F

/-- For the last variable, use the actual signed isomorphism of the
brutal tail with the shifted syzygy resolution. Its shift removes the
same variable from the degree at which length is evaluated. -/
theorem lastTail_value (F : LengthTheory R) (W : FiniteComplex R) (i : ℤ) (n : ℕ) :
    F.value (i+n) (finiteTensor (resolutionTail X n) W)=averagingProfile X F i W n := by
  rw [F.iso _ _ (finiteTensor ((syzygyComplex X n).shift n) W)
    ((rightFunctor W.obj).mapIso (tailIso X n)),
    F.iso _ _ ((finiteTensor (syzygyComplex X n) W).shift n)
      (CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor (ModuleCat R)) (n:ℤ)), F.shift]
  simp [averagingProfile]

theorem minProfile_controlled {f g : ℕ → ℝ} {b : ℕ → ℝ}
    (hf : Controlled b f) (hfn : ∀ n, 0≤f n) (hgn : ∀ n, 0≤g n) :
    Controlled b (fun n : ℕ => min (f n) (g n)) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun n : ℕ => by
    rw [abs_of_nonneg (le_min (hfn n) (hgn n))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (h n))⟩

include hb hu A in
theorem lastLoss_controlled (F : LengthTheory R) (W : FiniteComplex R) (i : ℤ) :
    Controlled (envelope (bettiSeq X) 1)
      (fun n : ℕ => cutLoss F X (i+n) (W,[n])) := by
  have he : (fun n : ℕ => cutLoss F X (i+n) (W,[n])) =
      (fun n : ℕ => min (averagingProfile X F i W n)
        (F.value (i+n) (finiteTensor X.freeCpx.toFiniteComplex W))) := by
    funext n
    simp only [cutLoss,tailProduct,middleProduct,lastTail_value]
  rw [he]
  exact minProfile_controlled (averagingProfile_controlled X hb one_pos hu A F i W)
    (fun n : ℕ => F.nonneg _ _) (fun n : ℕ => F.nonneg _ _)

/-- All preceding losses admit averaging in the appended tail variable.
The final loss remains a separate function, dominated by the fixed
finite head times the original resolution. -/
theorem average_error_append (F : LengthTheory R) (W : FiniteComplex R)
    (i : ℤ) (ns : List ℕ) :
    Controlled (envelope (bettiSeq X) 1)
      (fun n : ℕ => errorTotal F X (i+n) W (ns++[n])) ∧
    bettiMean A (fun n : ℕ => errorTotal F X (i+n) W (ns++[n])) ≤
      errorTotal (averaged X hb hu A F) X i W ns +
        bettiMean A (fun n : ℕ => cutLoss F X (i+n) (headProduct X W ns,[n])) := by
  induction ns generalizing W with
  | nil =>
    have he : (fun n : ℕ => errorTotal F X (i+n) W ([]++[n])) =
        (fun n : ℕ => cutLoss F X (i+n) (W,[n])) := by funext n; simp [errorTotal]
    rw [he]
    exact ⟨lastLoss_controlled X hb hu A F W i, by simp [errorTotal,headProduct]⟩
  | cons m ms ih =>
    let W₁ := tailProduct X W (m::ms)
    let W₂ := middleProduct X W ms
    let p := fun n : ℕ => min (averagingProfile X F i W₁ n) (averagingProfile X F i W₂ n)
    let q := fun n : ℕ => errorTotal F X (i+n) (advance X W m) (ms++[n])
    have hp₁ := averagingProfile_controlled X hb one_pos hu A F i W₁
    have hp₂ := averagingProfile_controlled X hb one_pos hu A F i W₂
    have hp : Controlled (envelope (bettiSeq X) 1) p :=
      minProfile_controlled hp₁ (fun n : ℕ => F.nonneg _ _) (fun n : ℕ => F.nonneg _ _)
    have hq := ih (advance X W m)
    have he : (fun n : ℕ => errorTotal F X (i+n) W ((m::ms)++[n]))=p+q := by
      funext n
      change _ = p n + q n
      unfold errorTotal
      change cutLoss F X (i+n) (W,(m::ms)++[n])+_ = _
      unfold cutLoss
      dsimp only [List.cons_append]
      rw [show tailProduct X W (m::(ms++[n])) = tailProduct X W ((m::ms)++[n]) from rfl,
        tailProduct_append, show middleProduct X W (ms++[n]) =
          tailProduct X W₂ [n] from tailProduct_append _ _ _ _]
      simp only [tailProduct,lastTail_value,p,q,W₁,W₂]
      rfl
    rw [he]
    refine ⟨hp.add hq.1,?_⟩
    rw [bettiMean_add A hp hq.1]
    have hl : bettiMean A p ≤ min
        ((averaged X hb hu A F).value i W₁) ((averaged X hb hu A F).value i W₂) := by
      apply le_min
      · exact bettiMean_mono A hp hp₁ (fun n : ℕ => min_le_left _ _)
      · exact bettiMean_mono A hp hp₂ (fun n : ℕ => min_le_right _ _)
    exact add_le_add hl hq.2 |>.trans (by
      simp only [errorTotal,cutLoss,headProduct,W₁,W₂]; ring_nf; rfl)

/-- For the final loss at this averaging stage, its middle-complex
bound is polynomial of degree s-1, regardless of the earlier cuts. -/
theorem kill_lastLoss (G : MaximalGenerators R) (s d : ℕ) (hs : s-1≤d)
    (kill : ∀ f : ℕ → ℝ, Controlled (envelope (bettiSeq X) 1) f →
      (∃ C : ℝ, 0≤C ∧ ∀ n, |f n|≤C*(((n+1:ℕ):ℝ)^d * (1:ℝ)^n)) →
      bettiMean A f=0) (ns : List ℕ) :
    bettiMean A (fun n : ℕ => cutLoss (meanTheory G X hb hu A s) X (ns.sum+n:ℤ)
      (headProduct X (unitCpx R) ns,[n]))=0 := by
  let F := meanTheory G X hb hu A s
  let W := headProduct X (unitCpx R) ns
  apply kill _ (lastLoss_controlled X hb hu A F W ns.sum)
  obtain ⟨C,hC,h⟩ := (mean_head_poly G X hb hu A s ns).mono hs
  refine ⟨C*((ns.sum+1:ℕ):ℝ)^d,by positivity,fun n : ℕ => ?_⟩
  change |min (F.value (ns.sum+n:ℤ) _) (F.value (ns.sum+n:ℤ) _)| ≤ _
  rw [abs_of_nonneg (le_min (F.nonneg _ _) (F.nonneg _ _)), one_pow, mul_one]
  apply (min_le_right _ _).trans
  have hle : ((ns.sum+n+1:ℕ):ℝ) ≤ ((ns.sum+1:ℕ):ℝ)*((n+1:ℕ):ℝ) := by
    exact_mod_cast (show ns.sum+n+1 ≤ (ns.sum+1)*(n+1) by nlinarith [Nat.zero_le (ns.sum*n)])
  calc
    _ ≤ C*((ns.sum+n+1:ℕ):ℝ)^d := by
      change F.value ((ns.sum:ℤ)+n) (finiteTensor X.freeCpx.toFiniteComplex W) ≤ _
      simpa only [Nat.cast_add] using h (ns.sum+n)
    _ ≤ C*(((ns.sum+1:ℕ):ℝ)*((n+1:ℕ):ℝ))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) hC
    _ = _ := by rw [mul_pow]; ring

/-- One removal uses positivity of the same normalized mean. The
preceding losses continue with the next mean theory; the last loss is
zero because of its polynomial majorant. -/
theorem remove_last (G : MaximalGenerators R) (s d k : ℕ) (hs : s-1≤d)
    (kill : ∀ f : ℕ → ℝ, Controlled (envelope (bettiSeq X) 1) f →
      (∃ C : ℝ, 0≤C ∧ ∀ n, |f n|≤C*(((n+1:ℕ):ℝ)^d * (1:ℝ)^n)) →
      bettiMean A f=0)
    (H : ∀ ns : List ℕ, ns.length=k+1 →
      (ns.map (bettiSeq X)).prod ≤ errorTotal (meanTheory G X hb hu A s) X ns.sum
        (unitCpx R) ns)
    (ns : List ℕ) (hn : ns.length=k) :
    (ns.map (bettiSeq X)).prod ≤ errorTotal (meanTheory G X hb hu A (s+1)) X ns.sum
      (unitCpx R) ns := by
  let F := meanTheory G X hb hu A s
  let a := (ns.map (bettiSeq X)).prod
  have hp : Controlled (envelope (bettiSeq X) 1) (a • bettiSeq X) :=
    (Controlled.envelope_base (fun n : ℕ => (hb n).le) one_pos hu).smul a
  have hq := average_error_append X hb hu A F (unitCpx R) ns.sum ns
  have he : ∀ n, (a • bettiSeq X) n ≤ errorTotal F X ((ns.sum:ℤ)+n) (unitCpx R) (ns++[n]) := by
    intro n
    have h := H (ns++[n]) (by simp [hn])
    simpa [a,F,List.map_append,List.prod_append,List.sum_append] using h
  have h := bettiMean_mono A hp hq.1 he
  rw [bettiMean_smul A (Controlled.envelope_base (fun n : ℕ => (hb n).le) one_pos hu),
    bettiMean_self hb one_pos hu A, mul_one] at h
  have hh := h.trans hq.2
  rw [kill_lastLoss X hb hu A G s d hs kill ns, add_zero] at hh
  exact hh

end TruthMines.Core.RingTheory.LocalHomological.Codepth
