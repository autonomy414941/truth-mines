module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ReflectedGram

/-! The native P1 Hilbert packet stage of corrected OS II, on the exact reflected diagonal angular chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman (spacetimePoint)
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

/-- In P1 the doubled reflected diagonal belongs to the first positive
angular chart exactly when the packet's absolute angle sum is below pi/4. -/
def firstPacketAngles (m : ℕ) : Set (Fin m→ℝ) :=
  {a | ∑ i, |a i| < Real.pi/4}

abbrev firstPacketDomain (m : ℕ) := rightArgumentDomain (firstPacketAngles m)

theorem firstPacketDomain_open (m : ℕ) : IsOpen (firstPacketDomain m) :=
  rightArgumentDomain_open (isOpen_lt (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).abs) continuous_const)

private theorem firstPacketAngles_solid (m : ℕ) :
    ∀ x ∈ firstPacketAngles m, ∀ y : Fin m→ℝ, (∀ i, |y i|≤|x i|) → y∈firstPacketAngles m := by
  intro x hx y hy
  exact (Finset.sum_le_sum fun i _ => hy i).trans_lt hx

private theorem firstPacketDomain_vertical {m : ℕ} {z : Fin m→ℂ}
    (hz : z∈firstPacketDomain m) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I)∈firstPacketDomain m :=
  rightArgumentDomain_vertical (firstPacketAngles_solid m) hz ht

private theorem firstPacketDomain_subset {m : ℕ} :
    firstPacketDomain m ⊆ firstAngularDomain m := by
  intro z hz
  refine ⟨hz.1,?_⟩
  change ∑ i, |(z i).arg| < Real.pi/2
  have hh : ∑ i, |(z i).arg| < Real.pi/4 := hz.2
  linarith [Real.pi_pos]

private theorem abs_arg_star (z : ℂ) : |(star z).arg|=|z.arg| := by
  change |((starRingEnd ℂ) z).arg|=|z.arg|
  rw [Complex.arg_conj]
  split <;> simp_all

private theorem rightArgumentDomain_star {m : ℕ} {A : Set (Fin m→ℝ)}
    (hA : ∀ x∈A,∀ y : Fin m→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    {z : Fin m→ℂ} (hz : z∈rightArgumentDomain A) :
    (fun i => star (z i))∈rightArgumentDomain A := by
  refine ⟨fun i => ?_,hA _ hz.2 _ (fun i => (abs_arg_star (z i)).le)⟩
  change 0<((starRingEnd ℂ) (z i)).re
  have h : 0<(z i).re := hz.1 i
  simpa only [Complex.conj_re] using h

private theorem independentCutAngleSum {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    (∑ i, |(independentCutTime l c r i).arg|)=
      (∑ i, |(l i).arg|)+|c.arg|+(∑ j, |(r j).arg|) := by
  unfold independentCutTime
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,abs_arg_star]
  rw [show (∑ i : Fin m, |(l i.rev).arg|) = ∑ i : Fin m, |(l i).arg| from
    Equiv.sum_comp Fin.revPerm (fun i : Fin m => |(l i).arg|)]
  ring

theorem independentCutPositive {m n : ℕ} {l : Fin m→ℂ} {c : ℂ} {r : Fin n→ℂ}
    (hl : l∈positiveProductTube m) (hc : 0<c.re) (hr : r∈positiveProductTube n) :
    independentCutTime l c r∈positiveProductTube (m+(n+1)) := by
  intro i
  change 0<(independentCutTime l c r i).re
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutTime,Fin.append_left]
    change 0<((starRingEnd ℂ) (l j.rev)).re
    have h : 0<(l j.rev).re := hl j.rev
    simpa only [Complex.conj_re] using h
  · refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [independentCutTime,Fin.append_right,Fin.cons_zero] using hc
    · have h : 0<(r i).re := hr i
      simpa only [independentCutTime,Fin.append_right,Fin.cons_succ] using h

/-- Any two P1 packets, even of unequal lengths and with independently
positive anchors, give a genuine scalar A1 mixed Gram point. -/
theorem firstPacket_mixed_mem {m n : ℕ} {l : Fin m→ℂ} {r : Fin n→ℂ}
    {a : ℝ} (ha : 0<a) (hl : l∈firstPacketDomain m) (hr : r∈firstPacketDomain n) :
    independentCutTime l (a:ℂ) r∈firstAngularDomain (m+(n+1)) := by
  refine ⟨independentCutPositive hl.1 (by simpa only [Complex.ofReal_re] using ha) hr.1,?_⟩
  change ∑ i, |(independentCutTime l (a:ℂ) r i).arg| < Real.pi/2
  rw [independentCutAngleSum,Complex.arg_ofReal_of_nonneg ha.le,abs_zero,add_zero]
  have hL : ∑ i, |(l i).arg| < Real.pi/4 := hl.2
  have hR : ∑ j, |(r j).arg| < Real.pi/4 := hr.2
  linarith

private theorem firstPacketDomain_diagonal {m : ℕ} {a : ℝ} (ha : 0<a) :
    packetStateAngleDomain (firstAngleBase (m+(m+1))) a = firstPacketDomain m := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,?_⟩
    have hG : independentCutTime z (a:ℂ) z∈firstAngularDomain (m+(m+1)) := by
      simpa only [insertPhysicalPacketCut_reflected] using hz.2
    have hS : ∑ i, |(independentCutTime z (a:ℂ) z i).arg| < Real.pi/2 := hG.2
    rw [independentCutAngleSum,Complex.arg_ofReal_of_nonneg ha.le,abs_zero,add_zero] at hS
    change ∑ i, |(z i).arg| < Real.pi/4
    linarith
  · intro hz
    exact ⟨hz.1,by
      rw [insertPhysicalPacketCut_reflected]
      exact firstPacket_mixed_mem ha hz hz⟩

private theorem realCut_assemble {m n : ℕ} (a : ℝ) (l : Fin m→ℝ) (r : Fin n→ℝ) :
    insertPhysicalPacketCut (m:=m) (n:=n) (a:ℂ)
      (Fin.append (realVectorCutoff l) (realVectorCutoff r)) =
      realVectorCutoff (Fin.append (fun i : Fin m => l i.rev) (Fin.cons a r)) := by
  rw [insertPhysicalPacketCut_append]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left,realVectorCutoff]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.append_right,Fin.cons_zero,realVectorCutoff]
    · simp only [Fin.append_right,Fin.cons_succ,realVectorCutoff]

theorem native_vector_exists_on_actual_cut {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m)
    {A : Set (Fin (m+(m+1))→ℝ)} (hA : IsOpen A)
    (hSolid : ∀ x∈A,∀ y : Fin (m+(m+1))→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    (hZero : 0∈A) (J : (Fin (m+(m+1))→SpatialGap)→(Fin (m+(m+1))→ℂ)→ℂ)
    (hJa : ∀ x,AnalyticOnNhd ℂ (J x) (rightArgumentDomain A))
    (hJr : ∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=actualRealSchwinger h t x) :
    ∃ W : (Fin m→ℂ)→Hilb h.reflectedTimeData,
      DifferentiableOn ℂ W (packetStateAngleDomain A (2*(a:ℝ))) ∧
      ∀ t : Fin m→ℝ,(∀ i,0<t i) → W (realVectorCutoff t)=realSharpPacket h V a p t := by
  let k := m+(m+1)
  let c : ℝ := 2*(a:ℝ)
  have hc : 0<c := mul_pos zero_lt_two ha
  let x := independentCutSpace p.2 0 p.2
  obtain ⟨W,hW,hWr⟩ := same_OS_state_on_actual_packet_angle_cut
    (realSharpPacket h V a p) (A:=A)
    hA hSolid hc (hJa x) (by
      intro t u ht hu hTu
      have hT : ∀ i,0<t i := ht.1
      have hU : ∀ i,0<u i := hu.1
      rw [realPair_append,realCut_assemble]
      have hReal : ∀ i : Fin k,0<(Fin.append (fun i : Fin m => t i.rev) (Fin.cons c u)) i := by
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left] using hT j.rev
        · refine Fin.cases ?_ (fun j => ?_) j
          · simpa only [Fin.append_right,Fin.cons_zero] using hc
          · simpa only [Fin.append_right,Fin.cons_succ] using hU j
      rw [hJr x _ hReal]
      simpa only [x,c,independentCutSpace,two_mul,sub_self] using
        (hV.gram a a p p t u ha ha hT hU).symm)
  refine ⟨W,hW,fun t ht => hWr t ⟨realVectorCutoff_mem ht,?_⟩⟩
  have hStar : (fun i => star (realVectorCutoff t i))=realVectorCutoff t := by
    funext i
    exact Complex.conj_ofReal _
  rw [hStar,realCut_assemble]
  refine ⟨realVectorCutoff_mem (fun i => ?_),?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using ht j.rev
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.append_right,Fin.cons_zero] using hc
      · simpa only [Fin.append_right,Fin.cons_succ] using ht j
  · have hAngle : (fun i : Fin k => (realVectorCutoff
        (Fin.append (fun i : Fin m => t i.rev) (Fin.cons c t)) i).arg)=0 := by
      funext i
      apply Complex.arg_ofReal_of_nonneg
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using (ht j.rev).le
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.append_right,Fin.cons_zero] using hc.le
        · simpa only [Fin.append_right,Fin.cons_succ] using (ht j).le
    rw [hAngle]
    exact hZero

private theorem firstNative_vector_exists {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B : ℕ} {C : ℝ} {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → FirstAngularArityData h V M B C k (J k))
    (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m) :
    ∃ W : (Fin m→ℂ)→Hilb h.reflectedTimeData,
      DifferentiableOn ℂ W (firstPacketDomain m) ∧
      ∀ t : Fin m→ℝ,(∀ i,0<t i) → W (realVectorCutoff t)=realSharpPacket h V a p t := by
  have hk : 0<m+(m+1) := by omega
  obtain ⟨W,hW,hR⟩ := native_vector_exists_on_actual_cut h hV m a ha p
    (firstAngleBase_open _) (firstAngleBase_solid _) (by
      change ∑ i : Fin (m+(m+1)), |(0 : Fin (m+(m+1))→ℝ) i| < Real.pi/2
      simp [Real.pi_pos]) (J _) (hJ _ hk).analytic (hJ _ hk).trace
  have hc : 0 < 2*(a:ℝ) := mul_pos zero_lt_two ha
  have he := firstPacketDomain_diagonal (m:=m) hc
  rw [he] at hW
  exact ⟨W,hW,hR⟩

/-- Actual native states through P1, with the full mixed reflected Gram
from the actual A1 representative, not just a diagonal norm. The
original real state, time semigroup and vacuum all remain fixed. -/
structure FirstNativePacketsData {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord→Hilb h.reflectedTimeData)
    (J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData) : Prop where
  holomorphic : ∀ m (a : ℝ≥0), 0<a → ∀ p, DifferentiableOn ℂ (W m a p) (firstPacketDomain m)
  real : ∀ m (a : ℝ≥0) p t,0<a → (∀ i,0<t i) →
    W m a p (realVectorCutoff t)=realSharpPacket h V a p t
  gram : ∀ m n (a b : ℝ≥0) (p : PacketSpace m) (q : PacketSpace n)
    (z : Fin m→ℂ) (w : Fin n→ℂ),0<a → 0<b →
    z∈firstPacketDomain m → w∈firstPacketDomain n →
    inner ℂ (W m a p z) (W n b q w) =
      J (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
        (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w)
  advance : ∀ m (a s : ℝ≥0) p z,0<a → z∈firstPacketDomain m →
    W m (a+s) p z=intrinsicT_reflected h.reflectedTimeData s (W m a p z)
  joint : ∀ m,ContinuousOn (fun x : ℝ≥0×PacketSpace m×(Fin m→ℂ) =>
    W m x.1 x.2.1 x.2.2) (Ioi (0:ℝ≥0) ×ˢ ((univ : Set (PacketSpace m)) ×ˢ firstPacketDomain m))
  vacuum : ∀ m,0<m → ∀ (a : ℝ≥0) p z,0<a → z∈firstPacketDomain m →
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (W m a p z)=J m p.2 z
  unique : ∀ m (a : ℝ≥0) p,0<a → ∀ G : (Fin m→ℂ)→Hilb h.reflectedTimeData,
    DifferentiableOn ℂ G (firstPacketDomain m) →
    (∀ t : Fin m→ℝ,(∀ i,0<t i) → G (realVectorCutoff t)=realSharpPacket h V a p t) →
    EqOn (W m a p) G (firstPacketDomain m)

private theorem physicalBlock_reassemble {m n : ℕ} (u : Fin (m+n)→ℂ) :
    Fin.append (physicalLeftBlock m n u) (physicalRightBlock m n u)=u := by
  change Fin.append (fun i : Fin m => u (Fin.castAdd n i)) (fun i : Fin n => u (Fin.natAdd m i)) = u
  exact Fin.append_castAdd_natAdd

theorem native_mixed_on_actual_cut {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {m n : ℕ}
    {A : Set (Fin (m+(n+1))→ℝ)} {Al : Set (Fin m→ℝ)} {Ar : Set (Fin n→ℝ)}
    (hA : IsOpen A) (hAl : IsOpen Al) (hAr : IsOpen Ar)
    (hAs : ∀ x∈A,∀ y : Fin (m+(n+1))→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    (hAls : ∀ x∈Al,∀ y : Fin m→ℝ,(∀ i,|y i|≤|x i|) → y∈Al)
    (hArs : ∀ x∈Ar,∀ y : Fin n→ℝ,(∀ i,|y i|≤|x i|) → y∈Ar)
    (J : (Fin (m+(n+1))→SpatialGap)→(Fin (m+(n+1))→ℂ)→ℂ)
    (hJa : ∀ x,AnalyticOnNhd ℂ (J x) (rightArgumentDomain A))
    (hJr : ∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=actualRealSchwinger h t x) {a b : ℝ≥0} (ha : 0<a) (hb : 0<b)
    (p : PacketSpace m) (q : PacketSpace n)
    {Wl : (Fin m→ℂ)→Hilb h.reflectedTimeData}
    {Wr : (Fin n→ℂ)→Hilb h.reflectedTimeData}
    (hL : DifferentiableOn ℂ Wl (rightArgumentDomain Al))
    (hR : DifferentiableOn ℂ Wr (rightArgumentDomain Ar))
    (hLr : ∀ t : Fin m→ℝ,(∀ i,0<t i) →
      Wl (realVectorCutoff t)=realSharpPacket h V a p t)
    (hRr : ∀ t : Fin n→ℝ,(∀ i,0<t i) →
      Wr (realVectorCutoff t)=realSharpPacket h V b q t)
    {z : Fin m→ℂ} {w : Fin n→ℂ}
    (hz : z∈rightArgumentDomain Al) (hw : w∈rightArgumentDomain Ar)
    (hCut : independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w∈rightArgumentDomain A) :
    inner ℂ (Wl z) (Wr w) =
      J (independentCutSpace p.2 (q.1-p.1) q.2)
        (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w) := by
  let c : ℝ := (a:ℝ)+(b:ℝ)
  have hc : 0<c := add_pos ha hb
  let x := independentCutSpace p.2 (q.1-p.1) q.2
  let L := physicalLeftBlock m n
  let R := physicalRightBlock m n
  let Q := insertPhysicalPacketCut (m:=m) (n:=n) (c:ℂ)
  let D := (L ⁻¹' rightArgumentDomain Al ∩ R ⁻¹' rightArgumentDomain Ar) ∩
    Q ⁻¹' rightArgumentDomain A
  let K := J x ∘ Q
  have hD : IsOpen D :=
    (((rightArgumentDomain_open hAl).preimage L.continuous).inter
      ((rightArgumentDomain_open hAr).preimage R.continuous)).inter
      ((rightArgumentDomain_open hA).preimage
        (continuous_iff_continuousAt.mpr fun u => (physicalPacket_analytic (m:=m) (n:=n) (c:ℂ) u).continuousAt))
  have hK : DifferentiableOn ℂ K D := by
    intro u hu
    exact ((hJa x _ hu.2).comp
      (physicalPacket_analytic (m:=m) (n:=n) (c:ℂ) u)).differentiableAt.differentiableWithinAt
  have hFace : ∀ u∈D, L (fun i => star (u i))∈rightArgumentDomain Al ∧
      R u∈rightArgumentDomain Ar := by
    intro u hu
    have hE : L (fun i => star (u i))=fun i => star (L u i) := by funext i; rfl
    refine ⟨?_,hu.1.2⟩
    rw [hE]
    exact rightArgumentDomain_star hAls hu.1.1
  have hReal : ∀ t : Fin (m+n)→ℝ, realVectorCutoff t∈D →
      K (realVectorCutoff t)=inner ℂ (Wl (L (realVectorCutoff t))) (Wr (R (realVectorCutoff t))) := by
    intro t ht
    let l (i : Fin m) := t (Fin.castAdd n i)
    let r (i : Fin n) := t (Fin.natAdd m i)
    have hl : L (realVectorCutoff t)=realVectorCutoff l := by funext i; rfl
    have hr : R (realVectorCutoff t)=realVectorCutoff r := by funext i; rfl
    have hlt : ∀ i,0<l i := by
      intro i
      have h : 0<(L (realVectorCutoff t) i).re := ht.1.1.1 i
      simpa only [hl,realVectorCutoff,Complex.ofReal_re] using h
    have hrt : ∀ i,0<r i := by
      intro i
      have h : 0<(R (realVectorCutoff t) i).re := ht.1.2.1 i
      simpa only [hr,realVectorCutoff,Complex.ofReal_re] using h
    have hh : Fin.append (realVectorCutoff l) (realVectorCutoff r)=realVectorCutoff t := by
      rw [←hl,←hr]
      exact physicalBlock_reassemble _
    let u := Fin.append (fun i : Fin m => l i.rev) (Fin.cons c r)
    have hu : ∀ i,0<u i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [u,Fin.append_left] using hlt j.rev
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [u,Fin.append_right,Fin.cons_zero] using hc
        · simpa only [u,Fin.append_right,Fin.cons_succ] using hrt j
    calc
      K (realVectorCutoff t) = J x (realVectorCutoff u) := by
        change J x (Q (realVectorCutoff t))=_
        rw [←hh]
        exact congrArg (J x) (realCut_assemble c l r)
      _ = actualRealSchwinger h u x := hJr x u hu
      _ = inner ℂ (realSharpPacket h V a p l) (realSharpPacket h V b q r) := by
        simpa only [u,c,x,independentCutSpace] using (hV.gram a b p q l r ha hb hlt hrt).symm
      _ = inner ℂ (Wl (L (realVectorCutoff t))) (Wr (R (realVectorCutoff t))) := by
        rw [hl,hr,hLr l hlt,hRr r hrt]
  have hVertical : ∀ u∈D,∀ t ∈ Icc (0:ℝ) 1,physicalVertical u ((t:ℂ)*I)∈D := by
    intro u hu t ht
    have hl : L (physicalVertical u ((t:ℂ)*I))=physicalVertical (L u) ((t:ℂ)*I) := by
      funext i
      rfl
    have hr : R (physicalVertical u ((t:ℂ)*I))=physicalVertical (R u) ((t:ℂ)*I) := by
      funext i
      rfl
    refine ⟨⟨?_,?_⟩,?_⟩
    · change L (physicalVertical u ((t:ℂ)*I))∈rightArgumentDomain Al
      rw [hl]
      exact rightArgumentDomain_vertical hAls hu.1.1 ht
    · change R (physicalVertical u ((t:ℂ)*I))∈rightArgumentDomain Ar
      rw [hr]
      exact rightArgumentDomain_vertical hArs hu.1.2 ht
    · change Q (physicalVertical u ((t:ℂ)*I))∈rightArgumentDomain A
      have hQ : Q (physicalVertical u ((t:ℂ)*I))=physicalVertical (Q u) ((t:ℂ)*I) := by
        let f (z : ℂ) : ℂ := (z.re:ℂ)+((t:ℂ)*I)*(z.im:ℂ)
        have hf : f (c:ℂ)=(c:ℂ) := by simp [f]
        have hMap := packetCut_map (m:=m) (n:=n) f (c:ℂ) u
        rw [hf] at hMap
        exact hMap.symm
      rw [hQ]
      exact rightArgumentDomain_vertical hAs hu.2 ht
  have hEq := actual_mixed_state_gram_from_real (rightArgumentDomain_open hAl) (rightArgumentDomain_open hAr)
    hL hR hD hK hFace hReal hVertical
  let u : Fin (m+n)→ℂ := Fin.append (fun i => star (z i)) w
  have hLU : L u=fun i => star (z i) := by
    funext i
    simp only [L,u,physicalLeftBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,Fin.append_left]
  have hRU : R u=w := by
    funext i
    simp only [R,u,physicalRightBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,Fin.append_right]
  have hLC : L (fun i => star (u i))=z := by
    funext i
    simp [L,u,physicalLeftBlock,Fin.append_left]
  have hu : u∈D := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change L u∈rightArgumentDomain Al
      rw [hLU]
      exact rightArgumentDomain_star hAls hz
    · change R u∈rightArgumentDomain Ar
      rw [hRU]
      exact hw
    · change Q u∈rightArgumentDomain A
      dsimp only [Q,u]
      rw [insertPhysicalPacketCut_reflected]
      exact hCut
  have he := hEq hu
  change J x (Q u)=inner ℂ (Wl (L (fun i => star (u i)))) (Wr (R u)) at he
  rw [hLC,hRU] at he
  change J x (insertPhysicalPacketCut (m:=m) (n:=n) (c:ℂ)
    (Fin.append (fun i => star (z i)) w))=inner ℂ (Wl z) (Wr w) at he
  rw [insertPhysicalPacketCut_reflected] at he
  exact he.symm

private theorem firstNative_mixed {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B : ℕ} {C : ℝ} {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → FirstAngularArityData h V M B C k (J k))
    {m n : ℕ} {a b : ℝ≥0} (ha : 0<a) (hb : 0<b)
    (p : PacketSpace m) (q : PacketSpace n)
    {Wl : (Fin m→ℂ)→Hilb h.reflectedTimeData}
    {Wr : (Fin n→ℂ)→Hilb h.reflectedTimeData}
    (hL : DifferentiableOn ℂ Wl (firstPacketDomain m))
    (hR : DifferentiableOn ℂ Wr (firstPacketDomain n))
    (hLr : ∀ t : Fin m→ℝ,(∀ i,0<t i) →
      Wl (realVectorCutoff t)=realSharpPacket h V a p t)
    (hRr : ∀ t : Fin n→ℝ,(∀ i,0<t i) →
      Wr (realVectorCutoff t)=realSharpPacket h V b q t)
    {z : Fin m→ℂ} {w : Fin n→ℂ}
    (hz : z∈firstPacketDomain m) (hw : w∈firstPacketDomain n) :
    inner ℂ (Wl z) (Wr w) =
      J (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
        (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w) := by
  have hk : 0<m+(n+1) := by omega
  exact native_mixed_on_actual_cut h hV (firstAngleBase_open _)
    (isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const)
    (isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const)
    (firstAngleBase_solid _) (firstPacketAngles_solid _) (firstPacketAngles_solid _)
    (J _) (hJ _ hk).analytic (hJ _ hk).trace ha hb p q hL hR hLr hRr hz hw
    (firstPacket_mixed_mem (add_pos ha hb) hz hw)

theorem native_joint_on_actual_cut {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (m : ℕ) {A : Set (Fin (m+(m+1))→ℝ)} {U : Set (Fin m→ℂ)}
    (hA : IsOpen A)
    (J : (Fin (m+(m+1))→SpatialGap)→(Fin (m+(m+1))→ℂ)→ℂ)
    (hJc : ContinuousOn (fun w : (Fin (m+(m+1))→SpatialGap)×(Fin (m+(m+1))→ℂ) => J w.1 w.2)
      (univ×ˢrightArgumentDomain A))
    (hDiag : ∀ (a : ℝ≥0) z,0<a → z∈U →
      independentCutTime z (((a:ℝ)+(a:ℝ):ℝ):ℂ) z∈rightArgumentDomain A) (W : ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
    (hG : ∀ (a b : ℝ≥0) p q z w,0<a → 0<b →
      z∈U → w∈U →
      independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w∈rightArgumentDomain A →
      inner ℂ (W a p z) (W b q w)=
        J (independentCutSpace p.2 (q.1-p.1) q.2)
          (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w)) :
    ContinuousOn (fun x : ℝ≥0×PacketSpace m×(Fin m→ℂ) => W x.1 x.2.1 x.2.2)
      (Ioi (0:ℝ≥0) ×ˢ ((univ : Set (PacketSpace m)) ×ˢ U)) := by
  let k := m+(m+1)
  let P := ℝ≥0×PacketSpace m×(Fin m→ℂ)
  let S : Set P := Ioi (0:ℝ≥0) ×ˢ (univ ×ˢ U)
  let G (w : P×P) : (Fin k→SpatialGap)×(Fin k→ℂ) :=
    (independentCutSpace w.1.2.1.2 (w.2.2.1.1-w.1.2.1.1) w.2.2.1.2,
      independentCutTime w.1.2.2 (((w.1.1:ℝ)+(w.2.1:ℝ):ℝ):ℂ) w.2.2.2)
  have hGc : Continuous G := by
    dsimp only [G,P,k]
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [independentCutSpace,Fin.append_left]; fun_prop
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [independentCutSpace,Fin.append_right,Fin.cons_zero]; fun_prop
        · simp only [independentCutSpace,Fin.append_right,Fin.cons_succ]; fun_prop
    · apply continuous_pi
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [independentCutTime,Fin.append_left]
        exact Complex.continuous_conj.comp (by fun_prop)
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [independentCutTime,Fin.append_right,Fin.cons_zero]; fun_prop
        · simp only [independentCutTime,Fin.append_right,Fin.cons_succ]; fun_prop
  let D := G ⁻¹' ((univ : Set (Fin k→SpatialGap))×ˢrightArgumentDomain A)
  have hD : IsOpen D := (isOpen_univ.prod (rightArgumentDomain_open hA)).preimage hGc
  have hDD (x : P) (hx : x∈S) : (x,x)∈D :=
    ⟨mem_univ _,hDiag x.1 x.2.2 hx.1 hx.2.2⟩
  let K (w : P×P) := J (G w).1 (G w).2
  have hK : ContinuousOn K ((S×ˢS)∩D) :=
    hJc.comp hGc.continuousOn (fun _ hw => hw.2)
  exact BoundaryGram.continuousOn_of_mixed_gram_on
    (fun w : P => W w.1 w.2.1 w.2.2) K hD hDD hK (fun p q hp hq hCut =>
      hG p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2 hp.1 hq.1 hp.2.2 hq.2.2 hCut.2)

private theorem firstNative_joint {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData}
    {M B : ℕ} {C : ℝ} {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → FirstAngularArityData h V M B C k (J k))
    (m : ℕ) (W : ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
    (hG : ∀ (a b : ℝ≥0) p q z w,0<a → 0<b →
      z∈firstPacketDomain m → w∈firstPacketDomain m →
      inner ℂ (W a p z) (W b q w)=
        J (m+(m+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w)) :
    ContinuousOn (fun x : ℝ≥0×PacketSpace m×(Fin m→ℂ) => W x.1 x.2.1 x.2.2)
      (Ioi (0:ℝ≥0) ×ˢ ((univ : Set (PacketSpace m)) ×ˢ firstPacketDomain m)) :=
  native_joint_on_actual_cut h m (firstAngleBase_open _) (J _) (hJ _ (by omega)).joint
    (fun a z ha hz => firstPacket_mixed_mem (add_pos ha ha) hz hz) W
    (fun a b p q z w ha hb hz hw _ => hG a b p q z w ha hb hz hw)

theorem native_real_vacuum {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {m : ℕ} {a : ℝ≥0} (ha : 0<a) (p : PacketSpace m) (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (realSharpPacket h V a p t)=
      actualRealSchwinger h t p.2 := by
  let w := positiveRelativePointWord (a:ℝ) p.1 t p.2 ha ht
  have hv : realSharpPacket h V a p t=V w := by
    simp only [realSharpPacket,dite_eq_left ha,dite_eq_left ht,w]
  have hT : relativeTimes w.config=t := by
    funext i
    change relativeTimes (anchoredPacket (spacetimePoint (a:ℝ) p.1) t p.2) i=t i
    simpa [relativeTimes,timeGaps,spacetimePoint] using
      congrArg (fun v : Euclidean4 => v 0)
        (anchoredPacket_adjacent (spacetimePoint (a:ℝ) p.1) t p.2 i)
  have hS : spaceGaps w.config=p.2 := by
    funext i
    ext j
    change spaceGaps (anchoredPacket (spacetimePoint (a:ℝ) p.1) t p.2) i j=p.2 i j
    simpa [spaceGaps,spacetimePoint] using
      congrArg (fun v : Euclidean4 => v j.succ)
        (anchoredPacket_adjacent (spacetimePoint (a:ℝ) p.1) t p.2 i)
  rw [hv,hV.vacuum,hT,hS]
  rfl

theorem native_vacuum_on_actual_domain {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {m : ℕ} {A : Set (Fin m→ℝ)} (hA : IsOpen A)
    (hAs : ∀ x∈A,∀ y : Fin m→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    (J : (Fin m→SpatialGap)→(Fin m→ℂ)→ℂ)
    (hJa : ∀ x,DifferentiableOn ℂ (J x) (rightArgumentDomain A))
    (hJr : ∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=actualRealSchwinger h t x) {a : ℝ≥0} (ha : 0<a) (p : PacketSpace m)
    {W : (Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : DifferentiableOn ℂ W (rightArgumentDomain A))
    (hWr : ∀ t : Fin m→ℝ,(∀ i,0<t i) →
      W (realVectorCutoff t)=realSharpPacket h V a p t)
    {z : Fin m→ℂ} (hz : z∈rightArgumentDomain A) :
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (W z)=J p.2 z := by
  let L := innerSL ℂ (intrinsicVacuum_reflected h.reflectedTimeData)
  have hL : DifferentiableOn ℂ (fun u => L (W u)) (rightArgumentDomain A) := by
    intro u hu
    exact (L.differentiableAt.comp u ((hW u hu).differentiableAt ((rightArgumentDomain_open hA).mem_nhds hu))).differentiableWithinAt
  exact eq_of_real_along_physical_vertical (rightArgumentDomain_open hA) hL
    (hJa p.2)
    (fun t ht => by
      have hT : ∀ i,0<t i := ht.1
      change inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (W (realVectorCutoff t))=_
      rw [hWr t hT,native_real_vacuum h hV ha p t hT,hJr p.2 t hT])
    (fun s hs => rightArgumentDomain_vertical hAs hz hs)

private theorem firstNative_vacuum {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B : ℕ} {C : ℝ} {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → FirstAngularArityData h V M B C k (J k))
    {m : ℕ} (hm : 0<m) {a : ℝ≥0} (ha : 0<a) (p : PacketSpace m)
    {W : (Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : DifferentiableOn ℂ W (firstPacketDomain m))
    (hWr : ∀ t : Fin m→ℝ,(∀ i,0<t i) →
      W (realVectorCutoff t)=realSharpPacket h V a p t)
    {z : Fin m→ℂ} (hz : z∈firstPacketDomain m) :
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (W z)=J m p.2 z :=
  native_vacuum_on_actual_domain h hV
    (isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const)
    (firstPacketAngles_solid m) (J m)
    (fun x=>((hJ m hm).analytic x).differentiableOn.mono firstPacketDomain_subset)
    (hJ m hm).trace ha p hW hWr hz

/-- The original time semigroup moves anchor times also on the actual
complex packet chart, by analytic identity from the real packets. -/
theorem native_advance_on_actual_domain {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {m : ℕ} {A : Set (Fin m→ℝ)} (hA : IsOpen A)
    (hAs : ∀ x∈A,∀ y : Fin m→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    (W : ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
    (hWa : ∀ a : ℝ≥0,0<a → ∀ p,DifferentiableOn ℂ (W a p) (rightArgumentDomain A))
    (hWr : ∀ (a : ℝ≥0) p t,0<a → (∀ i,0<t i) →
      W a p (realVectorCutoff t)=realSharpPacket h V a p t)
    (a s : ℝ≥0) (p : PacketSpace m) (z : Fin m→ℂ) (ha : 0<a) (hz : z∈rightArgumentDomain A) :
    W (a+s) p z=intrinsicT_reflected h.reflectedTimeData s (W a p z) := by
  have ha' : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
  let T := intrinsicT_reflected h.reflectedTimeData s
  have hT : DifferentiableOn ℂ (fun u => T (W a p u)) (rightArgumentDomain A) := by
    intro u hu
    exact (T.differentiableAt.comp u ((hWa a ha p u hu).differentiableAt ((rightArgumentDomain_open hA).mem_nhds hu))).differentiableWithinAt
  exact eq_of_real_along_physical_vertical (rightArgumentDomain_open hA)
    (hWa (a+s) ha' p) hT
    (fun t ht => by
      have hT' : ∀ i,0<t i := ht.1
      rw [hWr (a+s) p t ha' hT',hWr a p t ha hT']
      exact hV.advance a s p t ha hT')
    (fun t ht => rightArgumentDomain_vertical hAs hz ht)

/-- The complete first native Hilbert packet stage P1, from the
already constructed A1 scalar family and the original P0 real states. -/
theorem corrected_OS_first_native_packets {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B : ℕ} {C : ℝ} {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → FirstAngularArityData h V M B C k (J k)) :
    ∃ W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData,
      FirstNativePacketsData h V J W := by
  classical
  let E := firstNative_vector_exists h hV hJ
  let W (m : ℕ) (a : ℝ≥0) (p : PacketSpace m) :=
    if ha : 0<a then (E m a ha p).choose else 0
  have hWa (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m) :
      DifferentiableOn ℂ (W m a p) (firstPacketDomain m) := by
    rw [show W m a p=(E m a ha p).choose by simp only [W,dite_eq_left ha]]
    exact (E m a ha p).choose_spec.1
  have hWr (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m)
      (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t := by
    rw [show W m a p=(E m a ha p).choose by simp only [W,dite_eq_left ha]]
    exact (E m a ha p).choose_spec.2 t ht
  have hG (m n : ℕ) (a b : ℝ≥0) (p : PacketSpace m) (q : PacketSpace n)
      (z : Fin m→ℂ) (w : Fin n→ℂ) (ha : 0<a) (hb : 0<b)
      (hz : z∈firstPacketDomain m) (hw : w∈firstPacketDomain n) :
      inner ℂ (W m a p z) (W n b q w)=J (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
        (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w) :=
    firstNative_mixed h hV hJ ha hb p q (hWa m a ha p) (hWa n b hb q)
      (hWr m a ha p) (hWr n b hb q) hz hw
  refine ⟨W,⟨hWa,fun m a p t ha ht => hWr m a ha p t ht,hG,?_,?_,?_,?_⟩⟩
  · intro m a s p z ha hz
    exact native_advance_on_actual_domain h hV
      (isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const)
      (firstPacketAngles_solid m) (W m) (hWa m)
      (fun a p t ha ht => hWr m a ha p t ht) a s p z ha hz
  · intro m
    exact firstNative_joint h hJ m (W m) (hG m m)
  · intro m hm a p z ha hz
    exact firstNative_vacuum h hV hJ hm ha p (hWa m a ha p) (hWr m a ha p) hz
  · intro m a p ha G hGa hGr z hz
    exact eq_of_real_along_physical_vertical (firstPacketDomain_open m)
      (hWa m a ha p) hGa
      (fun t ht => (hWr m a ha p t ht.1).trans (hGr t ht.1).symm)
      (fun t ht => firstPacketDomain_vertical hz ht)

/-- Actual P1 directly from the original collision-flat scalar family.
Retains the unique scalar A1 continuation and all original native
real data, constructing complex states in precisely the same physical
Hilbert space. This is not the full joint time tube exhaustion. -/
theorem primitive_OS_first_native_packets {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (V : PointWord→Hilb h.reflectedTimeData)
      (M B : ℕ) (C : ℝ) (J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
      (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData),
      PrimitiveOSRealSliceData S h ∧ NativeRealPacketsData h V ∧ 0<M ∧ 0<C ∧
      (∀ k,0<k → FirstAngularArityData h V M B C k (J k)) ∧ FirstNativePacketsData h V J W := by
  obtain ⟨F,h,V,M,B,C,J,hReal,hV,hM,hC,hJ⟩ := primitive_OS_first_angular_stage hS
  obtain ⟨W,hW⟩ := corrected_OS_first_native_packets h hV hJ
  exact ⟨F,h,V,M,B,C,J,W,hReal,hV,hM,hC,hJ,hW⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
