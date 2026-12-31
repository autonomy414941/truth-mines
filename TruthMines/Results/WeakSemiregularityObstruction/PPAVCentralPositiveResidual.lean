module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNativeCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawHomRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceHomFamilies
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormReduction
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorFamily
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceAdjacentExact
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralRawForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVRawCoordinates
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Exactness of the rightmost central positive Hom residual

After the actual rectangular degree-one reduction, the passive
incidence data are a vertex coboundary in each coordinate direction.
The active incidence data have the actual positive-oscillator primitive.
The resulting genuine matrix equation is transported to the native
Dolbeault total complex with its precise differential normalization.
-/
namespace TruthMines.Results.WeakSemiregularityObstruction
open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "A" => ppavCocycle10 (g:=3) le_rfl
local notation "B" => ppavCocycle6 (g:=3) le_rfl
local notation "δ" => ttDifferential
local notation "Δ" => (-4*Complex.I:ℂ)
local notation "T" => ttTotal (g:=3) le_rfl
local notation "DT" => ttTotalD (g:=3) le_rfl

private theorem ttPassive_potentials (a : Fin 3) (e : Fin 6→Fin 6→ℂ) :
    ∃ α β : Fin 6→ℂ, ∀ r n, (n=r∨n=d5NodeNext r)→d5ProbeDir n≠a→β r-α n=e r n := by
  let omitEdge : Fin 6 := Fin.castLE (by decide : 3≤6) a
  have homit : d5ProbeDir omitEdge=a := by fin_cases a <;> decide
  obtain ⟨α,hα⟩ := cycle_vertex_potentials (n:=6) (by decide) omitEdge
    (fun r=>e r r-e r (d5NodeNext r))
  have hn (r : Fin 6) : (⟨(r.val+1)%6,Nat.mod_lt _ (by decide)⟩ : Fin 6)=d5NodeNext r := by
    fin_cases r <;> decide
  let β (r : Fin 6) := if d5ProbeDir r=a then α (d5NodeNext r)+e r (d5NodeNext r) else α r+e r r
  refine ⟨α,β,?_⟩
  intro r n hi hp
  rcases hi with rfl|rfl
  · simp [β,hp]
  · by_cases hr:d5ProbeDir r=a
    · simp [β,hr]
    · have hro : r≠omitEdge := fun h=>hr (h ▸ homit)
      have h := hα r hro
      rw [hn] at h
      simp only [β,ite_eq_right hr]
      linear_combination -h

private def ttDiagA (α : Fin 6→ℂ) : MidA := Matrix.diagonal (fun i=>α (d5BlockLabel i))
private def ttDiagB (β : Fin 6→ℂ) : MidB := Matrix.diagonal β

private theorem ttDiagA_deck (α : Fin 6→ℂ) (v:PV) (L:LL):
    ttDiagA α*ppavJE10 L v=ppavJE10 L v*ttDiagA α := by
  ext i j
  rw [ttDiagA,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h:d5BlockLabel i=d5BlockLabel j
  · rw [h,mul_comm]
  · rw [ppavIncidenceJE10_offlabel L v i j h,mul_zero,zero_mul]

private theorem ttDiagB_deck (β : Fin 6→ℂ) (L:LL):
    ttDiagB β*ppavJ6 L=ppavJ6 L*ttDiagB β := by
  rw [ttDiagB,ppavJ6,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext r; exact mul_comm _ _

private theorem ttPosResidual_raw (F : Fin 3→PV→MidMat 6 10)
    (hs : ∀ a,ppavMidSmooth (F a)) (he : ∀ a,ppavPosDeck (F a)) (hc : ppavRawClosed1 F) :
    ∃ W : PV→MidMat 6 10, ppavMidSmooth W ∧ ppavPosDeck W ∧
      ∃ α β : Fin 3→Fin 6→ℂ, ∀ a v,
      F a v=ppavRectMatrixD a W v+ttDiagB (β a)*ppavG0 v-ppavG0 v*ttDiagA (α a) := by
  obtain ⟨W,hWs,hWe,c,d,hW⟩ := ppavPosRaw1_representatives F hs he hc
  let e (a : Fin 3) (r n : Fin 6) := ppavPos1Coeff (d5ProbeDir n) (ppavIncExtend c r n) (ppavIncExtend d r n) a
  choose α β hα using (fun a=>ttPassive_potentials a (e a))
  choose Q hQs hQe hQD using (fun t : Fin 6×Fin 2=>ppavIncidencePositiveRaw_exact t.1 (ppavDetectFrom t))
  let k (t : Fin 6×Fin 2) := let n:=ppavDetectFrom t; let a:=d5ProbeDir n; e a t.1 n-(β a t.1-α a n)
  let W' := ppavIncSum k Q
  have hW's := ppavIncSum_smooth k Q hQs
  have hW'e := ppavIncSum_pos_deck k Q hQe
  refine ⟨fun v=>W v+W' v,ppavMidSmooth_add _ _ hWs hW's,?_,α,β,?_⟩
  · intro v L
    rw [Matrix.add_mul,Matrix.mul_add,hWe v L,hW'e v L]
  · intro a v
    have hD := ppavIncSum_D k Q hQs a v
    simp_rw [hQD] at hD
    let k' : IncCoord := fun t=>if a=d5ProbeDir (ppavDetectFrom t) then k t else 0
    have hsumm : ppavRectMatrixD a W' v=ppavIncSum k' (fun t=>ppavIncidenceGTarget t.1 (ppavDetectFrom t)) v := by
      rw [hD]
      unfold ppavIncSum
      apply Finset.sum_congr rfl
      intro t _
      by_cases h:a=d5ProbeDir (ppavDetectFrom t) <;> simp [k',h]
    rw [ppavMidD_add _ _ hWs hW's,hsumm]
    have hF := hW a v
    have hFe := sub_eq_iff_eq_add.mp hF
    rw [hFe]
    ext r i
    simp only [Matrix.add_apply,Matrix.sub_apply]
    rw [ttDiagA,ttDiagB,Matrix.diagonal_mul,Matrix.mul_diagonal,ppavIncSum_G_entry,ppavPosClass1_entry]
    let n:=d5BlockLabel i
    change e a r n*ppavG0 v r i+_ = _+ppavIncExtend k' r n*ppavG0 v r i+β a r*ppavG0 v r i-ppavG0 v r i*α a n
    by_cases hr:n=r
    · by_cases hp:a=d5ProbeDir n
      · have he : ppavIncExtend k' r n=e a r n-(β a r-α a n) := by
          simp [ppavIncExtend,hr,k',k,ppavDetectFrom,hp]
        rw [he]; ring
      · have hp' : a≠d5ProbeDir r:=by simpa only [hr] using hp
        have he : ppavIncExtend k' r n=0 := by simp [ppavIncExtend,hr,k',ppavDetectFrom,hp']
        rw [he,←hα a r n (Or.inl hr) (Ne.symm hp)]; ring
    · by_cases hn:n=d5NodeNext r
      · by_cases hp:a=d5ProbeDir n
        · have he : ppavIncExtend k' r n=e a r n-(β a r-α a n) := by
            simp [ppavIncExtend,hr,hn,k',k,ppavDetectFrom,hp,Ne.symm (ppavIncFrom_ne_next r)]
          rw [he]; ring
        · have hp' : a≠d5ProbeDir (d5NodeNext r):=by simpa only [hn] using hp
          have he : ppavIncExtend k' r n=0 := by simp [ppavIncExtend,hn,k',ppavDetectFrom,hp',Ne.symm (ppavIncFrom_ne_next r)]
          rw [he,←hα a r n (Or.inr hn) (Ne.symm hp)]; ring
      · rw [ppavG0_off_incidence r i hr hn v]; ring

private def ttRawOf0 {m n:ℕ} (F:PV→MidMat m n):ttRaw m n 0:=fun _ v=>F v

private theorem ttRawOf0_alt {m n:ℕ} (F:PV→MidMat m n):ttRawAlternating (ttRawOf0 F):=by
  constructor
  · intro j h
    exact False.elim (h (fun i=>Fin.elim0 i))
  · intro j σ v
    have h:σ=1:=(by decide:∀ σ:Equiv.Perm (Fin 0),σ=1) σ
    subst σ
    simp [ttRawOf0]

private theorem ttRawD_of0 {m n:ℕ} (F:PV→MidMat m n) (j:Fin 1→Fin 3) (v:PV):
    ttRawD (ttRawOf0 F) j v=ppavRectMatrixD (j 0) F v:=by
  unfold ttRawD
  rw [Fin.sum_univ_one]
  change (-1:ℂ)^0 • ppavRectMatrixD (j 0) F v=_
  simp

private def ttRawSection0 {m n:ℕ} (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:PV→MidMat m n) (hs:ppavMidSmooth F) (hd:ttRawDeck C E (ttRawOf0 F)):
    ttSections C E 0 :=
  ttRawSection C E (ttRawOf0 F) (ttRawOf0_alt F) (fun _=>hs) hd

private theorem ttRawSection0_extract {m n:ℕ} (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:PV→MidMat m n) (hs:ppavMidSmooth F) (hd:ttRawDeck C E (ttRawOf0 F)):
    ttRawExtract (ttRawSection0 C E F hs hd).val=ttRawOf0 F:=
  ttRawRealize_extract _ (ttRawOf0_alt F)

private theorem ttCentralG_eval (v:PV):ttG (g:=3) le_rfl (d5ZCoordInv v)=ppavG0 v:=by
  simp [ttG,d5CoverProj_three,d5ZCoord_right_inv]

private theorem ttCentralGA_extract (C:ttSections A A 1) (j:Fin 1→Fin 3) (v:PV):
    ttRawExtract (ttGA le_rfl A 1 C).val j v=ppavG0 v*ttRawExtract C.val j v:=by
  change ttEval (ttLeft (ttG le_rfl) C.val) (d5ZCoordInv v) (ttNormalizedBasis ∘ j)=_
  rw [ttEval_left,ttCentralG_eval]
  rfl

private theorem ttCentralAG_extract (E:ttSections B B 1) (j:Fin 1→Fin 3) (v:PV):
    ttRawExtract (ttAG le_rfl B 1 E).val j v=ttRawExtract E.val j v*ppavG0 v:=by
  change ttEval (ttRight E.val (ttG le_rfl)) (d5ZCoordInv v) (ttNormalizedBasis ∘ j)=_
  rw [ttEval_right,ttCentralG_eval]
  rfl

private theorem ttPosResidual_total_exact (V:ttSections B A 1) (hV:δ B A 1 V=0):
    ∃ u:T 0,DT 0 u=(0,0,0,V) :=by
  let F:=ttRawTo1 (ttRawExtract V.val)
  have hs(a:Fin 3):ppavMidSmooth (F a):=ttRawExtract_smooth V.val V.property.1 ![a]
  have hd(a:Fin 3):ppavPosDeck (F a):=
    (ttRawDeck_BA _).mp (ttRawExtract_deck B A V.val V.property.2.2) ![a]
  have hc:ppavRawClosed1 F:=ttRawTo1_closed B A V hV
  obtain ⟨W,hWs,hWe,α,β,hW⟩:=ttPosResidual_raw F hs hd hc
  let C:=ttRawSection1 A A (fun a _=>ttDiagA (α a)) (fun _ _ _=>contDiff_const)
    ((ttRawDeck_AA _).mpr (fun j L v=>ttDiagA_deck (α (j 0)) v L))
  let E:=ttRawSection1 B B (fun a _=>ttDiagB (β a)) (fun _ _ _=>contDiff_const)
    ((ttRawDeck_BB _).mpr (fun j L _=>ttDiagB_deck (β (j 0)) L))
  let W₀:=ttRawSection0 B A W hWs ((ttRawDeck_BA _).mpr (fun _=>hWe))
  have hC:δ A A 1 C=0:=ttRawSection1_closed _ _ _ _ _
    (fun a b v=>by rw [ppavMidD_const,ppavMidD_const])
  have hE:δ B B 1 E=0:=ttRawSection1_closed _ _ _ _ _
    (fun a b v=>by rw [ppavMidD_const,ppavMidD_const])
  refine ⟨(0,C,E,Δ • W₀),?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact map_zero _
  · change δ A A 1 C+ttSign 2 • ttAG le_rfl A 2 0=0
    rw [hC,map_zero,smul_zero,add_zero]
  · change δ B B 1 E+ttSign 2 • ttGA le_rfl B 2 0=0
    rw [hE,map_zero,smul_zero,add_zero]
  · change δ B A 0 (Δ • W₀)+ttSign 1 • (ttGA le_rfl A 1 C-ttAG le_rfl B 1 E)=V
    rw [ttSec_map_smul,show ttSign 1=(-1:ℂ) by norm_num [ttSign]]
    apply Subtype.ext
    change Δ • ttD W₀.val+(-1:ℂ) • ((ttGA le_rfl A 1 C).val-(ttAG le_rfl B 1 E).val)=V.val
    have hsign : (-1:ℂ) • ((ttGA le_rfl A 1 C).val-(ttAG le_rfl B 1 E).val)=
        (ttAG le_rfl B 1 E).val-(ttGA le_rfl A 1 C).val := by
      funext y i j
      change (-1:ℂ) • ((ttGA le_rfl A 1 C).val y i j-(ttAG le_rfl B 1 E).val y i j)=
        (ttAG le_rfl B 1 E).val y i j-(ttGA le_rfl A 1 C).val y i j
      ext z
      simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,smul_eq_mul]
      ring
    rw [hsign]
    apply ttRawExtract_injective
    · exact (Δ • δ B A 0 W₀+(ttAG le_rfl B 1 E-ttGA le_rfl A 1 C)).property.2.1
    · exact V.property.2.1
    have hadd:=map_add (ttRawExtractLM 6 10 1) (Δ • ttD W₀.val)
      ((ttAG le_rfl B 1 E).val-(ttGA le_rfl A 1 C).val)
    have hsub:=map_sub (ttRawExtractLM 6 10 1) (ttAG le_rfl B 1 E).val (ttGA le_rfl A 1 C).val
    change ttRawExtract (Δ • ttD W₀.val+((ttAG le_rfl B 1 E).val-(ttGA le_rfl A 1 C).val))=
      ttRawExtract (Δ • ttD W₀.val)+ttRawExtract ((ttAG le_rfl B 1 E).val-(ttGA le_rfl A 1 C).val) at hadd
    change ttRawExtract ((ttAG le_rfl B 1 E).val-(ttGA le_rfl A 1 C).val)=
      ttRawExtract (ttAG le_rfl B 1 E).val-ttRawExtract (ttGA le_rfl A 1 C).val at hsub
    rw [hadd,hsub,ttRawExtract_D_eq W₀.val W₀.property.1,
      show ttRawExtract W₀.val=ttRawOf0 W from ttRawSection0_extract _ _ _ _ _]
    funext j v
    change ttRawD (ttRawOf0 W) j v+
      (ttRawExtract (ttAG le_rfl B 1 E).val j v-ttRawExtract (ttGA le_rfl A 1 C).val j v)=ttRawExtract V.val j v
    rw [ttRawD_of0,ttCentralAG_extract,ttCentralGA_extract,
      show ttRawExtract C.val=ttRawOf1 (fun a _=>ttDiagA (α a)) from ttRawSection1_extract _ _ _ _ _,
      show ttRawExtract E.val=ttRawOf1 (fun a _=>ttDiagB (β a)) from ttRawSection1_extract _ _ _ _ _]
    have h:=hW (j 0) v
    have hj:(![j 0]:Fin 1→Fin 3)=j:=by funext i;fin_cases i;rfl
    change ttRawExtract V.val ![j 0] v= _ at h
    rw [hj] at h
    rw [h]
    change ppavRectMatrixD (j 0) W v+
      (ttDiagB (β (j 0))*ppavG0 v-ppavG0 v*ttDiagA (α (j 0)))=_
    abel

end
end TruthMines.Results.WeakSemiregularityObstruction
