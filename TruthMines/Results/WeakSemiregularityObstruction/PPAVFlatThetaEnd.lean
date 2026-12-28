module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVThetaBlockAssembly
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVRankTwoFlatEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatDeckCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatRectCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Actual central block-diagonal theta endomorphism cohomology

The only surviving flat diagonal classes are their original scalar trace
means. Zero such means give a smooth primitive on the actual lattice in
degree one and two.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

private def ppavAFlatTrace1 (A:PV→FlatMatA)
    (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j)) (he:ppavAFlatEquivariant A)
    (n:Fin 6) (hd:d5RectDegree n=4):M₀ :=
  ppavFlatScalarSection (fun v=>ppavAExtract1 n (A v))
    (hs (d5RowStart n) (d5RowStart n)) (ppavAExtract1_deck A he n hd)

private def ppavAFlatTrace2 (A:PV→FlatMatA)
    (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j)) (he:ppavAFlatEquivariant A)
    (n:Fin 6) (hd:d5RectDegree n=2):M₀ :=
  ppavPauliFlatSection (d5ProbeDir n) 0 (fun v=>ppavAExtract2 n (A v)) (ppavPBaseEB n)
    (fun i j=>hs (d5RowPairIndex n i) (d5RowPairIndex n j)) (ppavAExtract2_deck A he n hd)

private theorem ppavAFlatTrace1_value (A:PV→FlatMatA)
    (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j)) (he:ppavAFlatEquivariant A)
    (n:Fin 6) (hd:d5RectDegree n=4) (v:PV):
    (ppavAFlatTrace1 A hs he n hd).val v=A v (d5RowStart n) (d5RowStart n) := rfl

private theorem ppavAFlatTrace2_value (A:PV→FlatMatA)
    (hs:∀ i j,ContDiff ℝ ∞ (fun v=>A v i j)) (he:ppavAFlatEquivariant A)
    (n:Fin 6) (hd:d5RectDegree n=2) (v:PV):
    (ppavAFlatTrace2 A hs he n hd).val v=
      (A v (d5RowPairIndex n 0) (d5RowPairIndex n 0)+
       A v (d5RowPairIndex n 1) (d5RowPairIndex n 1))/2 := rfl

private theorem ppavAExtract1_exact_one (n:Fin 6) (hn:d5RectDegree n=4)
    (u:Fin 3→PV→FlatMatA)
    (hs:∀ a i j,ContDiff ℝ ∞ (fun v=>u a v i j)) (he:∀ a,ppavAFlatEquivariant (u a))
    (hc:∀ a b v,ppavRectMatrixD a (u b) v=ppavRectMatrixD b (u a) v)
    (hm:∀ a,ppavTraceMean 0 1 2 (ppavAFlatTrace1 (u a) (hs a) (he a) n hn)=0):
    ∃ w:PV→ℂ,ContDiff ℝ ∞ w ∧ (∀ (L:LL) v,w (v+ppavZCoord L.val)=w v) ∧
      ∀ a v,d5RectD a w v=ppavAExtract1 n (u a v) := by
  let f a v:=ppavAExtract1 n (u a v)
  have hS (a:Fin 3):ContDiff ℝ ∞ (f a):=hs a _ _
  have hE (a:Fin 3) (L:LL) (v:PV):f a (v+ppavZCoord L.val)=f a v :=
    ppavAExtract1_deck (u a) (he a) n hn L v
  have hC (a b:Fin 3) (v:PV):d5RectD a (f b) v=d5RectD b (f a) v :=
    congrArg (ppavAExtract1 n) (hc a b v)
  obtain ⟨w,hw,hd,h'⟩:=ppavFlatScalar_rep_one f hS hE hC
  refine ⟨w,hw,hd,fun a v=>?_⟩
  have h:=h' a v
  change f a v-d5RectD a w v=ppavTraceMean 0 1 2 (ppavAFlatTrace1 (u a) (hs a) (he a) n hn) at h
  rw [hm] at h
  exact (sub_eq_zero.mp h).symm

private theorem ppavAExtract2_exact_one (n:Fin 6) (hn:d5RectDegree n=2)
    (u:Fin 3→PV→FlatMatA)
    (hs:∀ a i j,ContDiff ℝ ∞ (fun v=>u a v i j)) (he:∀ a,ppavAFlatEquivariant (u a))
    (hc:∀ a b v,ppavRectMatrixD a (u b) v=ppavRectMatrixD b (u a) v)
    (hm:∀ a,ppavTraceMean 0 1 2 (ppavAFlatTrace2 (u a) (hs a) (he a) n hn)=0):
    ∃ w:PV→FlatMat2,(∀ i j,ContDiff ℝ ∞ (fun v=>w v i j)) ∧
      ppavRankTwoEquivariant (d5ProbeDir n) (ppavPBaseEB n) w ∧
      ∀ a v,ppavRectMatrixD a w v=ppavAExtract2 n (u a v) := by
  let f a v:=ppavAExtract2 n (u a v)
  have hS (a:Fin 3) (i j:Fin 2):ContDiff ℝ ∞ (fun v=>f a v i j):=hs a _ _
  have hE (a:Fin 3):ppavRankTwoEquivariant (d5ProbeDir n) (ppavPBaseEB n) (f a):=
    ppavAExtract2_deck (u a) (he a) n hn
  have hC (a b:Fin 3) (v:PV):ppavRectMatrixD a (f b) v=ppavRectMatrixD b (f a) v :=
    congrArg (ppavAExtract2 n) (hc a b v)
  obtain ⟨w,hw,hd,h'⟩:=ppavRankTwoFlat_rep_one (d5ProbeDir n) (ppavPBaseEB n) f hS hE hC
  refine ⟨w,hw,hd,fun a v=>?_⟩
  have h:=h' a v
  change f a v-ppavRectMatrixD a w v=ppavTraceMean 0 1 2
    (ppavAFlatTrace2 (u a) (hs a) (he a) n hn) • (1:FlatMat2) at h
  rw [hm,zero_smul] at h
  exact (sub_eq_zero.mp h).symm

private theorem ppavAExtract1_exact_two (n:Fin 6) (hn:d5RectDegree n=4)
    (u:Fin 3→Fin 3→PV→FlatMatA)
    (hs:∀ a b i j,ContDiff ℝ ∞ (fun v=>u a b v i j)) (he:∀ a b,ppavAFlatEquivariant (u a b))
    (hd:∀ a v,u a a v=0) (ha:∀ a b v,u a b v= -u b a v)
    (hc:∀ a b c v,ppavRectMatrixD a (u b c) v-ppavRectMatrixD b (u a c) v+
      ppavRectMatrixD c (u a b) v=0)
    (hm:∀ a b,ppavTraceMean 0 1 2 (ppavAFlatTrace1 (u a b) (hs a b) (he a b) n hn)=0):
    ∃ w:Fin 3→PV→ℂ,(∀ a,ContDiff ℝ ∞ (w a)) ∧
      (∀ a (L:LL) v,w a (v+ppavZCoord L.val)=w a v) ∧
      ∀ a b v,d5RectD a (w b) v-d5RectD b (w a) v=ppavAExtract1 n (u a b v) := by
  let f a b v:=ppavAExtract1 n (u a b v)
  have hS (a b:Fin 3):ContDiff ℝ ∞ (f a b):=hs a b _ _
  have hE (a b:Fin 3) (L:LL) (v:PV):f a b (v+ppavZCoord L.val)=f a b v :=
    ppavAExtract1_deck (u a b) (he a b) n hn L v
  have hD (a:Fin 3) (v:PV):f a a v=0:=congrArg (ppavAExtract1 n) (hd a v)
  have hA (a b:Fin 3) (v:PV):f a b v= -f b a v:=congrArg (ppavAExtract1 n) (ha a b v)
  have hC (a b c:Fin 3) (v:PV):d5RectD a (f b c) v-d5RectD b (f a c) v+
      d5RectD c (f a b) v=0:=congrArg (ppavAExtract1 n) (hc a b c v)
  obtain ⟨w,hw,hdeck,h'⟩:=ppavFlatScalar_rep_two f hS hE hD hA hC
  refine ⟨w,hw,hdeck,fun a b v=>?_⟩
  have h:=h' a b v
  change f a b v-(d5RectD a (w b) v-d5RectD b (w a) v)=ppavTraceMean 0 1 2
    (ppavAFlatTrace1 (u a b) (hs a b) (he a b) n hn) at h
  rw [hm] at h
  exact (sub_eq_zero.mp h).symm

private theorem ppavAExtract2_exact_two (n:Fin 6) (hn:d5RectDegree n=2)
    (u:Fin 3→Fin 3→PV→FlatMatA)
    (hs:∀ a b i j,ContDiff ℝ ∞ (fun v=>u a b v i j)) (he:∀ a b,ppavAFlatEquivariant (u a b))
    (hd:∀ a v,u a a v=0) (ha:∀ a b v,u a b v= -u b a v)
    (hc:∀ a b c v,ppavRectMatrixD a (u b c) v-ppavRectMatrixD b (u a c) v+
      ppavRectMatrixD c (u a b) v=0)
    (hm:∀ a b,ppavTraceMean 0 1 2 (ppavAFlatTrace2 (u a b) (hs a b) (he a b) n hn)=0):
    ∃ w:Fin 3→PV→FlatMat2,(∀ a i j,ContDiff ℝ ∞ (fun v=>w a v i j)) ∧
      (∀ a,ppavRankTwoEquivariant (d5ProbeDir n) (ppavPBaseEB n) (w a)) ∧
      ∀ a b v,ppavRectMatrixD a (w b) v-ppavRectMatrixD b (w a) v=ppavAExtract2 n (u a b v) := by
  let f a b v:=ppavAExtract2 n (u a b v)
  have hS (a b:Fin 3) (i j:Fin 2):ContDiff ℝ ∞ (fun v=>f a b v i j):=hs a b _ _
  have hE (a b:Fin 3):ppavRankTwoEquivariant (d5ProbeDir n) (ppavPBaseEB n) (f a b):=
    ppavAExtract2_deck (u a b) (he a b) n hn
  have hD (a:Fin 3) (v:PV):f a a v=0:=congrArg (ppavAExtract2 n) (hd a v)
  have hA (a b:Fin 3) (v:PV):f a b v= -f b a v:=congrArg (ppavAExtract2 n) (ha a b v)
  have hC (a b c:Fin 3) (v:PV):ppavRectMatrixD a (f b c) v-ppavRectMatrixD b (f a c) v+
      ppavRectMatrixD c (f a b) v=0:=congrArg (ppavAExtract2 n) (hc a b c v)
  obtain ⟨w,hw,hdeck,h'⟩:=ppavRankTwoFlat_rep_two (d5ProbeDir n) (ppavPBaseEB n) f hS hE hD hA hC
  refine ⟨w,hw,hdeck,fun a b v=>?_⟩
  have h:=h' a b v
  change f a b v-(ppavRectMatrixD a (w b) v-ppavRectMatrixD b (w a) v)=ppavTraceMean 0 1 2
    (ppavAFlatTrace2 (u a b) (hs a b) (he a b) n hn) • (1:FlatMat2) at h
  rw [hm,zero_smul] at h
  exact (sub_eq_zero.mp h).symm

/-- A smooth closed degree-one endomorphism of the original block-diagonal
theta bundle with zero scalar trace means admits a genuine diagonal-block
primitive with the full ten-dimensional lattice automorphy. -/
private theorem ppavAFlat_exact_one (u:Fin 3→PV→FlatMatA)
    (hs:∀ a i j,ContDiff ℝ ∞ (fun v=>u a v i j)) (he:∀ a,ppavAFlatEquivariant (u a))
    (hdiag:∀ a v,ppavAFlatDiagonal (u a v))
    (hc:∀ a b v,ppavRectMatrixD a (u b) v=ppavRectMatrixD b (u a) v)
    (hm1:∀ n (hn:d5RectDegree n=4) a,
      ppavTraceMean 0 1 2 (ppavAFlatTrace1 (u a) (hs a) (he a) n hn)=0)
    (hm2:∀ n (hn:d5RectDegree n=2) a,
      ppavTraceMean 0 1 2 (ppavAFlatTrace2 (u a) (hs a) (he a) n hn)=0):
    ∃ w:PV→FlatMatA,(∀ i j,ContDiff ℝ ∞ (fun v=>w v i j)) ∧
      ppavAFlatEquivariant w ∧ (∀ v,ppavAFlatDiagonal (w v)) ∧
      ∀ a v,ppavRectMatrixD a w v=u a v := by
  obtain ⟨w0,s0,e0,d0⟩:=ppavAExtract1_exact_one 0 (by decide) u hs he hc (hm1 0 (by decide))
  obtain ⟨w1,s1,e1,d1⟩:=ppavAExtract2_exact_one 1 (by decide) u hs he hc (hm2 1 (by decide))
  obtain ⟨w2,s2,e2,d2⟩:=ppavAExtract2_exact_one 2 (by decide) u hs he hc (hm2 2 (by decide))
  obtain ⟨w3,s3,e3,d3⟩:=ppavAExtract1_exact_one 3 (by decide) u hs he hc (hm1 3 (by decide))
  obtain ⟨w4,s4,e4,d4⟩:=ppavAExtract2_exact_one 4 (by decide) u hs he hc (hm2 4 (by decide))
  obtain ⟨w5,s5,e5,d5⟩:=ppavAExtract2_exact_one 5 (by decide) u hs he hc (hm2 5 (by decide))
  refine ⟨fun v=>ppavAAssemble (w0 v) (w1 v) (w2 v) (w3 v) (w4 v) (w5 v),
    ppavAAssemble_smooth w0 w1 w2 w3 w4 w5 s0 s1 s2 s3 s4 s5,
    ppavAAssemble_deck w0 w1 w2 w3 w4 w5 e0 e1 e2 e3 e4 e5,
    fun v=>ppavAAssemble_diagonal _ _ _ _ _ _,fun a v=>?_⟩
  rw [ppavAAssemble_D,d0,d1,d2,d3,d4,d5]
  exact ppavAAssemble_extract _ (hdiag a v)

/-- The corresponding genuine degree-two cohomology vanishing after the
six scalar trace means vanish. The primitive has the original block
support, smoothness, and cocycle. -/
private theorem ppavAFlat_exact_two (u:Fin 3→Fin 3→PV→FlatMatA)
    (hs:∀ a b i j,ContDiff ℝ ∞ (fun v=>u a b v i j)) (he:∀ a b,ppavAFlatEquivariant (u a b))
    (hdiag:∀ a b v,ppavAFlatDiagonal (u a b v))
    (hd:∀ a v,u a a v=0) (ha:∀ a b v,u a b v= -u b a v)
    (hc:∀ a b c v,ppavRectMatrixD a (u b c) v-ppavRectMatrixD b (u a c) v+
      ppavRectMatrixD c (u a b) v=0)
    (hm1:∀ n (hn:d5RectDegree n=4) a b,
      ppavTraceMean 0 1 2 (ppavAFlatTrace1 (u a b) (hs a b) (he a b) n hn)=0)
    (hm2:∀ n (hn:d5RectDegree n=2) a b,
      ppavTraceMean 0 1 2 (ppavAFlatTrace2 (u a b) (hs a b) (he a b) n hn)=0):
    ∃ w:Fin 3→PV→FlatMatA,(∀ a i j,ContDiff ℝ ∞ (fun v=>w a v i j)) ∧
      (∀ a,ppavAFlatEquivariant (w a)) ∧ (∀ a v,ppavAFlatDiagonal (w a v)) ∧
      ∀ a b v,ppavRectMatrixD a (w b) v-ppavRectMatrixD b (w a) v=u a b v := by
  obtain ⟨w0,s0,e0,d0⟩:=ppavAExtract1_exact_two 0 (by decide) u hs he hd ha hc (hm1 0 (by decide))
  obtain ⟨w1,s1,e1,d1⟩:=ppavAExtract2_exact_two 1 (by decide) u hs he hd ha hc (hm2 1 (by decide))
  obtain ⟨w2,s2,e2,d2⟩:=ppavAExtract2_exact_two 2 (by decide) u hs he hd ha hc (hm2 2 (by decide))
  obtain ⟨w3,s3,e3,d3⟩:=ppavAExtract1_exact_two 3 (by decide) u hs he hd ha hc (hm1 3 (by decide))
  obtain ⟨w4,s4,e4,d4⟩:=ppavAExtract2_exact_two 4 (by decide) u hs he hd ha hc (hm2 4 (by decide))
  obtain ⟨w5,s5,e5,d5⟩:=ppavAExtract2_exact_two 5 (by decide) u hs he hd ha hc (hm2 5 (by decide))
  refine ⟨fun a v=>ppavAAssemble (w0 a v) (w1 a v) (w2 a v) (w3 a v) (w4 a v) (w5 a v),
    fun a=>ppavAAssemble_smooth (w0 a) (w1 a) (w2 a) (w3 a) (w4 a) (w5 a)
      (s0 a) (s1 a) (s2 a) (s3 a) (s4 a) (s5 a),
    fun a=>ppavAAssemble_deck (w0 a) (w1 a) (w2 a) (w3 a) (w4 a) (w5 a)
      (e0 a) (e1 a) (e2 a) (e3 a) (e4 a) (e5 a),
    fun a v=>ppavAAssemble_diagonal _ _ _ _ _ _,fun a b v=>?_⟩
  rw [ppavAAssemble_D,ppavAAssemble_D,ppavAAssemble_sub,d0,d1,d2,d3,d4,d5]
  exact ppavAAssemble_extract _ (hdiag a b v)

end
end TruthMines.Results.WeakSemiregularityObstruction
