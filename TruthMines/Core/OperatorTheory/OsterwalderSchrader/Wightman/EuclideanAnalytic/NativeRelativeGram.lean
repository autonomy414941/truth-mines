module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NativePointGram
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.LorentzGeometry

/-! Exact physical relative gaps and time advance in the original native OS Hilbert space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization


/-- Translate the existing genuine positive cumulative gap lift by its
absolute first insertion point. -/
def anchoredPacket {k : ℕ} (anchor : Euclidean4) (t : Fin k → ℝ)
    (x : Fin k → SpatialGap) : Tuples (k+1) :=
  fun j => anchor + positiveAbsoluteLift k (relativeIncrement t x) j

theorem anchoredPacket_adjacent {k : ℕ} (anchor : Euclidean4) (t : Fin k → ℝ)
    (x : Fin k → SpatialGap) (i : Fin k) :
    anchoredPacket anchor t x i.succ - anchoredPacket anchor t x i.castSucc =
      spacetimePoint (t i) (x i) := by
  have h := positiveAbsoluteLift_succ (relativeIncrement t x) i
  change _ = spacetimePoint (t i) (x i) at h
  unfold anchoredPacket
  rw [←h]
  abel

theorem anchoredPacket_positive {k : ℕ} (anchor : Euclidean4) (t : Fin k → ℝ)
    (x : Fin k → SpatialGap) (ha : 0 < anchor 0) (ht : ∀ i,0<t i) :
    PositiveTimeChamber (anchoredPacket anchor t x) := by
  have hP : StrictMono (fun j => positiveAbsoluteLift k (relativeIncrement t x) j 0) :=
    positiveAbsoluteLift_strict _ (fun i => by simpa [relativeIncrement] using ht i)
  constructor
  · intro j
    have hj := hP.monotone (Fin.zero_le j)
    rw [positiveAbsoluteLift_zero] at hj
    change 0 ≤ positiveAbsoluteLift k (relativeIncrement t x) j 0 at hj
    change 0 < anchor 0 + positiveAbsoluteLift k (relativeIncrement t x) j 0
    linarith
  · intro i j hij
    change anchor 0 + positiveAbsoluteLift k (relativeIncrement t x) i 0 <
      anchor 0 + positiveAbsoluteLift k (relativeIncrement t x) j 0
    linarith [hP hij]

theorem normalizedCutSlots_arity (m n : ℕ) :
    (m+(n+1))+1=(m+1)+(n+1) := by omega

def normalizedCutSlots {m n : ℕ} (L : Tuples (m+1)) (R : Tuples (n+1)) :
    Tuples ((m+(n+1))+1) :=
  fun i => gluedPoint L R (Fin.cast (normalizedCutSlots_arity m n) i)

/-- Ordinary reversed-left concatenation, with no time reversal. The same
slot geometry also underlies the reflected Euclidean cut. -/
def normalizedJoinedSlots {m n : ℕ} (L : Tuples (m+1)) (R : Tuples (n+1)) :
    Tuples ((m+(n+1))+1) :=
  fun i=>Fin.append (fun j : Fin (m+1)=>L j.rev) R (Fin.cast (normalizedCutSlots_arity m n) i)

private theorem normalizedCutSlots_eq_joined {m n : ℕ} (L : Tuples (m+1)) (R : Tuples (n+1)) :
    normalizedCutSlots L R=normalizedJoinedSlots (fun j=>timeFlip (L j)) R := by
  funext i
  change gluedPoint L R (Fin.cast (normalizedCutSlots_arity m n) i)=
    Fin.append (fun j : Fin (m+1)=>timeFlip (L j.rev)) R (Fin.cast (normalizedCutSlots_arity m n) i)
  refine Fin.addCases (fun j=>?_) (fun j=>?_) (Fin.cast (normalizedCutSlots_arity m n) i)
  · rw [gluedPoint_left_eval,Fin.append_left]
  · rw [gluedPoint_right_eval,Fin.append_right]

theorem normalized_joined_all_increments {m n : ℕ} (L : Tuples (m+1)) (R : Tuples (n+1)) :
    let X := normalizedJoinedSlots L R
    (fun j : Fin (m+(n+1)) => X j.succ-X j.castSucc) =
      Fin.append (fun i : Fin m => -(L i.rev.succ-L i.rev.castSucc))
        (Fin.cons (R 0-L 0) (fun j : Fin n => R j.succ-R j.castSucc)) := by
  dsimp only
  funext j
  let h := normalizedCutSlots_arity m n
  change Fin.append (fun i : Fin (m+1)=>L i.rev) R (Fin.cast h j.succ) -
    Fin.append (fun i : Fin (m+1)=>L i.rev) R (Fin.cast h j.castSucc)=_
  refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
  · have e₀ : Fin.cast h (Fin.castAdd (n+1) i).castSucc = Fin.castAdd (n+1) i.castSucc := Fin.ext rfl
    have e₁ : Fin.cast h (Fin.castAdd (n+1) i).succ = Fin.castAdd (n+1) i.succ := Fin.ext rfl
    rw [e₀,e₁,Fin.append_left,Fin.append_left,Fin.append_left,Fin.rev_succ,Fin.rev_castSucc,neg_sub]
  · refine Fin.cases ?_ (fun i : Fin n => ?_) i
    · have e₀ : Fin.cast h (Fin.natAdd m (0:Fin (n+1))).castSucc = Fin.castAdd (n+1) (Fin.last m) := by
        apply Fin.ext
        change m+0=m
        omega
      have e₁ : Fin.cast h (Fin.natAdd m (0:Fin (n+1))).succ = Fin.natAdd (m+1) (0:Fin (n+1)) := by
        apply Fin.ext
        change m+0+1=m+1+0
        omega
      rw [e₀,e₁,Fin.append_right,Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.rev_last]
    · have e₀ : Fin.cast h (Fin.natAdd m i.succ).castSucc = Fin.natAdd (m+1) i.castSucc := by
        apply Fin.ext
        change m+(i.val+1)=m+1+i.val
        omega
      have e₁ : Fin.cast h (Fin.natAdd m i.succ).succ = Fin.natAdd (m+1) i.succ := by
        apply Fin.ext
        change m+(i.val+1)+1=m+1+(i.val+1)
        omega
      rw [e₀,e₁,Fin.append_right,Fin.append_right,Fin.append_right,Fin.cons_succ]

private theorem negativeMirror_increment (t : ℝ) (p : SpatialGap) :
    -timeFlip (spacetimePoint t p)=spacetimePoint t (-p) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [timeFlip_apply,spacetimePoint]
  · simp [timeFlip_apply,spacetimePoint]

private theorem betweenAnchors_increment (a b : ℝ) (p q : SpatialGap) :
    spacetimePoint b q-timeFlip (spacetimePoint a p) = spacetimePoint (a+b) (q-p) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [timeFlip_apply,spacetimePoint,add_comm]
  · simp [timeFlip_apply,spacetimePoint]

/-- All consecutive gaps of a genuinely reflected and glued pair of
positive packets: time gaps on the left reverse in order, spatial
gaps there also change sign, and the exact central gap joins the
two first anchors. The formula includes empty internal blocks. -/
theorem real_normalized_cut_all_increments {m n : ℕ}
    (a b : ℝ) (p q : SpatialGap)
    (tL : Fin m→ℝ) (xL : Fin m→SpatialGap) (tR : Fin n→ℝ) (xR : Fin n→SpatialGap) :
    let L := anchoredPacket (spacetimePoint a p) tL xL
    let R := anchoredPacket (spacetimePoint b q) tR xR
    let X := normalizedCutSlots L R
    (fun j : Fin (m+(n+1)) => X j.succ-X j.castSucc) =
      Fin.append (fun i : Fin m => spacetimePoint (tL i.rev) (-xL i.rev))
        (Fin.cons (spacetimePoint (a+b) (q-p)) (fun j : Fin n => spacetimePoint (tR j) (xR j))) := by
  dsimp only
  let L := anchoredPacket (spacetimePoint a p) tL xL
  let R := anchoredPacket (spacetimePoint b q) tR xR
  change (fun j : Fin (m+(n+1)) => normalizedCutSlots L R j.succ-normalizedCutSlots L R j.castSucc) = _
  rw [normalizedCutSlots_eq_joined,normalized_joined_all_increments]
  funext j
  refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
  · rw [Fin.append_left,Fin.append_left,←map_sub,
      anchoredPacket_adjacent (spacetimePoint a p) tL xL,negativeMirror_increment]
  · refine Fin.cases ?_ (fun i : Fin n => ?_) i
    · rw [Fin.append_right,Fin.append_right,Fin.cons_zero,Fin.cons_zero]
      have hP : L 0=spacetimePoint a p := by simp [L,anchoredPacket,positiveAbsoluteLift_zero]
      have hQ : R 0=spacetimePoint b q := by simp [R,anchoredPacket,positiveAbsoluteLift_zero]
      rw [hP,hQ]
      exact betweenAnchors_increment a b p q
    · rw [Fin.append_right,Fin.append_right,Fin.cons_succ,Fin.cons_succ]
      exact anchoredPacket_adjacent (spacetimePoint b q) tR xR i

/-- Exact cutoff-word parametrization needed to compare the actual
real scalar seed to the Gram on every physical cut. -/
theorem real_normalized_cut_time_space {m n : ℕ} (a b : ℝ) (p q : SpatialGap)
    (tL : Fin m→ℝ) (xL : Fin m→SpatialGap) (tR : Fin n→ℝ) (xR : Fin n→SpatialGap) :
    let X := normalizedCutSlots (anchoredPacket (spacetimePoint a p) tL xL)
      (anchoredPacket (spacetimePoint b q) tR xR)
    relativeTimes X = Fin.append (fun i : Fin m => tL i.rev) (Fin.cons (a+b) tR) ∧
    spaceGaps X = Fin.append (fun i : Fin m => -xL i.rev) (Fin.cons (q-p) xR) := by
  dsimp only
  have h := real_normalized_cut_all_increments a b p q tL xL tR xR
  dsimp only at h
  constructor
  · funext j
    refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
    · simpa [relativeTimes,timeGaps,Fin.append_left,spacetimePoint] using
        congrArg (fun v : Euclidean4 => v 0) (congrFun h (Fin.castAdd (n+1) i))
    · refine Fin.cases ?_ (fun i : Fin n => ?_) i
      · simpa [relativeTimes,timeGaps,Fin.append_right,Fin.cons_zero,spacetimePoint] using
          congrArg (fun v : Euclidean4 => v 0) (congrFun h (Fin.natAdd m (0 : Fin (n+1))))
      · simpa [relativeTimes,timeGaps,Fin.append_right,Fin.cons_succ,spacetimePoint] using
          congrArg (fun v : Euclidean4 => v 0) (congrFun h (Fin.natAdd m i.succ))
  · funext j
    ext s
    refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
    · simpa [spaceGaps,Fin.append_left,spacetimePoint] using
        congrArg (fun v : Euclidean4 => v s.succ) (congrFun h (Fin.castAdd (n+1) i))
    · refine Fin.cases ?_ (fun i : Fin n => ?_) i
      · simpa [spaceGaps,Fin.append_right,Fin.cons_zero,spacetimePoint] using
          congrArg (fun v : Euclidean4 => v s.succ) (congrFun h (Fin.natAdd m (0 : Fin (n+1))))
      · simpa [spaceGaps,Fin.append_right,Fin.cons_succ,spacetimePoint] using
          congrArg (fun v : Euclidean4 => v s.succ) (congrFun h (Fin.natAdd m i.succ))

def positiveRelativePointWord {k : ℕ} (a : ℝ) (p : SpatialGap)
    (t : Fin k→ℝ) (x : Fin k→SpatialGap) (ha : 0<a) (ht : ∀ i,0<t i) : PointWord :=
  ⟨k,⟨anchoredPacket (spacetimePoint a p) t x,
    anchoredPacket_positive (spacetimePoint a p) t x ha ht⟩⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

open scoped NNReal

private theorem positiveRelativePointWord_advance {k : ℕ} (a : ℝ≥0) (s : ℝ≥0)
    (p : SpatialGap) (t : Fin k→ℝ) (x : Fin k→SpatialGap)
    (ha : 0<a) (ht : ∀ i,0<t i) :
    have hb : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    (positiveRelativePointWord a p t x ha ht).advance s =
      positiveRelativePointWord (a+s : ℝ≥0) p t x hb ht := by
  dsimp only
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  funext j
  change anchoredPacket (spacetimePoint a p) t x j + timeVector s =
    anchoredPacket (spacetimePoint (a+s:ℝ≥0) p) t x j
  have hShift : spacetimePoint (a+s : ℝ≥0) p = spacetimePoint a p+timeVector s := by
    ext i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [spacetimePoint,timeVector]
    · simp [spacetimePoint,timeVector]
  rw [hShift]
  simp only [anchoredPacket]
  abel


private theorem density_cast_arity {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n m : ℕ} (eq : n=m) (X : Tuples m) :
    correctedPhysicalDensity h n (fun i => X (Fin.cast eq i)) =
      correctedPhysicalDensity h m X := by
  subst m
  rfl

/-- The very same actual V has the full mixed relative kernel and
the time-advance identity required by the complex state construction. -/
theorem corrected_OS_native_advance_and_relative_gram {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected),
      (∀ w (B : PointMasks w.config), Tendsto (maskVector h.reflectedTimeData B) atTop (𝓝 (V w))) ∧
      (∀ {k : ℕ} (a s : ℝ≥0) (p : SpatialGap)
        (t : Fin k→ℝ) (x : Fin k→SpatialGap)
        (ha : 0<a) (ht : ∀ i,0<t i),
        have hb : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
        V (positiveRelativePointWord (a+s:ℝ≥0) p t x hb ht) =
          intrinsicT_reflected h.reflectedTimeData s (V (positiveRelativePointWord a p t x ha ht))) ∧
      ∀ {m n : ℕ} (a b : ℝ) (p q : SpatialGap)
        (tL : Fin m→ℝ) (xL : Fin m→SpatialGap) (tR : Fin n→ℝ) (xR : Fin n→SpatialGap)
        (ha : 0<a) (hb : 0<b) (hL : ∀ i,0<tL i) (hR : ∀ i,0<tR i),
        inner ℂ (V (positiveRelativePointWord a p tL xL ha hL))
          (V (positiveRelativePointWord b q tR xR hb hR)) =
          actualRealSchwinger h (Fin.append (fun i : Fin m => tL i.rev) (Fin.cons (a+b) tR))
            (Fin.append (fun i : Fin m => -xL i.rev) (Fin.cons (q-p) xR)) := by
  obtain ⟨V,hV,hMask,hCov⟩ := corrected_OS_advance_covariant_real_point_states h
  refine ⟨V,hMask,?_,?_⟩
  · intro k a s p t x ha ht
    dsimp only
    rw [hCov,positiveRelativePointWord_advance a s p t x ha ht]
  · intro m n a b p q tL xL tR xR ha hb hL hR
    let w := positiveRelativePointWord a p tL xL ha hL
    let v := positiveRelativePointWord b q tR xR hb hR
    let X := normalizedCutSlots (anchoredPacket (spacetimePoint a p) tL xL)
      (anchoredPacket (spacetimePoint b q) tR xR)
    obtain ⟨ht,hx⟩ := real_normalized_cut_time_space a b p q tL xL tR xR
    change inner ℂ (V w) (V v)=_
    change relativeTimes X = _ at ht
    change spaceGaps X = _ at hx
    rw [hV w v]
    have hEq : correctedPhysicalDensity h ((m+1)+(n+1)) (gluedPoint w.config v.config) =
        correctedPhysicalDensity h ((m+(n+1))+1) X := by
      change correctedPhysicalDensity h ((m+1)+(n+1)) (gluedPoint w.config v.config) =
        correctedPhysicalDensity h ((m+(n+1))+1)
          (fun i => gluedPoint w.config v.config (Fin.cast (normalizedCutSlots_arity m n) i))
      exact (density_cast_arity h (normalizedCutSlots_arity m n)
        (gluedPoint w.config v.config)).symm
    change correctedPhysicalDensity h ((m+1)+(n+1)) (gluedPoint w.config v.config) = _
    rw [hEq,physicalDensity_eq_real_schwinger,ht,hx]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
