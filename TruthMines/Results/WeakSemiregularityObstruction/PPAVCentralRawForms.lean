module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVRawCoordinates
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMiddleCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Central raw degree-one and degree-two arrays in the true native complex
-/
namespace TruthMines.Results.WeakSemiregularityObstruction
open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "A" => ppavCocycle10 (g:=3) le_rfl
local notation "B" => ppavCocycle6 (g:=3) le_rfl
local notation "Δ" => (-4*Complex.I:ℂ)

private def ttRawOf1 {m n:ℕ} (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ):ttRaw m n 1 :=
  fun j v=>F (j 0) v
private def ttRawOf2 {m n:ℕ} (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ):ttRaw m n 2 :=
  fun j v=>F (j 0) (j 1) v

private def ttRawTo1 {m n:ℕ} (F:ttRaw m n 1):Fin 3→PV→Matrix (Fin m) (Fin n) ℂ:=
  fun a v=>F ![a] v
private def ttRawTo2 {m n:ℕ} (F:ttRaw m n 2):Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ:=
  fun a b v=>F ![a,b] v

private theorem ttRawOf1_to1 {m n:ℕ} (F:ttRaw m n 1):ttRawOf1 (ttRawTo1 F)=F:=by
  funext j v
  change F ![j 0] v=F j v
  congr 1
  funext i;fin_cases i;rfl

private theorem ttRawOf2_to2 {m n:ℕ} (F:ttRaw m n 2):ttRawOf2 (ttRawTo2 F)=F:=by
  funext j v
  change F ![j 0,j 1] v=F j v
  congr 1
  funext i;fin_cases i <;> rfl

private theorem ttRawOf1_alt {m n:ℕ} (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ):ttRawAlternating (ttRawOf1 F):=by
  constructor
  · intro j h
    exact False.elim (h (fun _ _ _=>Subsingleton.elim _ _))
  · intro j σ v
    have h:σ=1:=(by decide : ∀ σ:Equiv.Perm (Fin 1),σ=1) σ
    subst σ
    simp [ttRawOf1]

private theorem ttRawOf2_alt {m n:ℕ} (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (h:ppavRawAlt2 F):
    ttRawAlternating (ttRawOf2 F):=by
  constructor
  · intro j hj v
    have he:= (by decide:∀ j:Fin 2→Fin 3,¬Function.Injective j→j 0=j 1) j hj
    simp only [ttRawOf2]
    rw [he,h.1]
  · intro j σ v
    rcases (by decide:∀ σ:Equiv.Perm (Fin 2),σ=1∨σ=Equiv.swap 0 1) σ with he|he
    · subst σ;simp [ttRawOf2]
    · subst σ
      change F (j 1) (j 0) v=Equiv.Perm.sign (Equiv.swap 0 1) • F (j 0) (j 1) v
      rw [h.2 (j 1) (j 0) v,Equiv.Perm.sign_swap (by decide : (0:Fin 2)≠1)]
      simp

private theorem ttRawTo2_alt {m n:ℕ} (F:ttRaw m n 2) (h:ttRawAlternating F):
    ppavRawAlt2 (ttRawTo2 F):=by
  constructor
  · intro a v
    apply h.1
    intro h'
    exact (by decide:(0:Fin 2)≠1) (h' (show (![a,a]:Fin 2→Fin 3) 0=![a,a] 1 from rfl))
  · intro a b v
    have he:=h.2 (![b,a]) (Equiv.swap 0 1) v
    have hswap:(![b,a]:Fin 2→Fin 3)∘Equiv.swap 0 1=![a,b]:=by
      funext i;fin_cases i <;> rfl
    rw [hswap,Equiv.Perm.sign_swap (by decide : (0:Fin 2)≠1)] at he
    simpa [ttRawTo2] using he

private theorem ttRawD_of1 {m n:ℕ} (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (j:Fin 2→Fin 3) (v:PV):
    ttRawD (ttRawOf1 F) j v=ppavRectMatrixD (j 0) (F (j 1)) v-
      ppavRectMatrixD (j 1) (F (j 0)) v:=by
  unfold ttRawD
  rw [Fin.sum_univ_two]
  change (-1:ℂ)^0 • ppavRectMatrixD (j 0) (F (j 1)) v+
    (-1:ℂ)^1 • ppavRectMatrixD (j 1) (F (j 0)) v=_
  simp [sub_eq_add_neg]

private theorem ttRawD_of2 {m n:ℕ} (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (j:Fin 3→Fin 3) (v:PV):
    ttRawD (ttRawOf2 F) j v=ppavRectMatrixD (j 0) (F (j 1) (j 2)) v-
      ppavRectMatrixD (j 1) (F (j 0) (j 2)) v+
      ppavRectMatrixD (j 2) (F (j 0) (j 1)) v:=by
  unfold ttRawD
  rw [Fin.sum_univ_three]
  change (-1:ℂ)^0 • ppavRectMatrixD (j 0) (F (j 1) (j 2)) v+
    (-1:ℂ)^1 • ppavRectMatrixD (j 1) (F (j 0) (j 2)) v+
    (-1:ℂ)^2 • ppavRectMatrixD (j 2) (F (j 0) (j 1)) v=_
  simp [sub_eq_add_neg]

private theorem ttRawDeck_AA {k:ℕ} (f:ttRaw 10 10 k):
    ttRawDeck A A f↔∀ j (l:LL) v,f j (v+ppavZCoord l.val)*ppavJE10 l v=ppavJE10 l v*f j v:=by
  unfold ttRawDeck
  constructor <;> intro h j l v
  · have he:=h j l v
    rw [ttCentralA_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)] at he
    exact he
  · rw [ttCentralA_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)]
    exact h j l v

private theorem ttRawDeck_BB {k:ℕ} (f:ttRaw 6 6 k):
    ttRawDeck B B f↔∀ j (l:LL) v,f j (v+ppavZCoord l.val)*ppavJ6 l=ppavJ6 l*f j v:=by
  unfold ttRawDeck
  constructor <;> intro h j l v
  · have he:=h j l v
    rw [ttCentralB_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)] at he
    exact he
  · rw [ttCentralB_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)]
    exact h j l v

private theorem ttRawDeck_AB {k:ℕ} (f:ttRaw 10 6 k):
    ttRawDeck A B f↔∀ j,ppavNegDeck (f j):=by
  unfold ttRawDeck ppavNegDeck
  constructor
  · intro h j v l
    have he:=h j l v
    rw [ttCentralA_J,ttCentralB_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)] at he
    exact he
  · intro h j l v
    rw [ttCentralA_J,ttCentralB_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)]
    exact h j v l

private theorem ttRawDeck_BA {k:ℕ} (f:ttRaw 6 10 k):
    ttRawDeck B A f↔∀ j,ppavPosDeck (f j):=by
  unfold ttRawDeck ppavPosDeck
  constructor
  · intro h j v l
    have he:=h j l v
    rw [ttCentralA_J,ttCentralB_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)] at he
    exact he
  · intro h j l v
    rw [ttCentralA_J,ttCentralB_J,ttCancelTheta _ (ppavJTheta_ne_zero _ _)]
    exact h j v l

variable {m n:ℕ}
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)

private def ttRawSection1 (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (hs:∀ a i j,ContDiff ℝ ∞ (fun v=>F a v i j)) (hd:ttRawDeck C E (ttRawOf1 F)):
    ttSections C E 1 :=
  ttRawSection C E (ttRawOf1 F) (ttRawOf1_alt F) (fun j=>hs (j 0)) hd

private def ttRawSection2 (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (hs:∀ a b i j,ContDiff ℝ ∞ (fun v=>F a b v i j)) (ha:ppavRawAlt2 F)
    (hd:ttRawDeck C E (ttRawOf2 F)):
    ttSections C E 2 :=
  ttRawSection C E (ttRawOf2 F) (ttRawOf2_alt F ha) (fun j=>hs (j 0) (j 1)) hd

private theorem ttRawSection1_extract (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (hs:∀ a i j,ContDiff ℝ ∞ (fun v=>F a v i j)) (hd:ttRawDeck C E (ttRawOf1 F)):
    ttRawExtract (ttRawSection1 C E F hs hd).val=ttRawOf1 F:=
  ttRawRealize_extract _ (ttRawOf1_alt F)

private theorem ttRawSection2_extract (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (hs:∀ a b i j,ContDiff ℝ ∞ (fun v=>F a b v i j)) (ha:ppavRawAlt2 F)
    (hd:ttRawDeck C E (ttRawOf2 F)):
    ttRawExtract (ttRawSection2 C E F hs ha hd).val=ttRawOf2 F:=
  ttRawRealize_extract _ (ttRawOf2_alt F ha)

private theorem ttRawSection1_closed (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (hs:∀ a i j,ContDiff ℝ ∞ (fun v=>F a v i j))
    (hd:ttRawDeck C E (ttRawOf1 F)) (hc:ppavRawClosed1 F):
    ttDifferential C E 1 (ttRawSection1 C E F hs hd)=0:=by
  apply Subtype.ext
  change ttD (ttRawRealize (ttRawOf1 F))=0
  have hzero:ttRawD (ttRawOf1 F)=0:=by
    funext j v
    rw [ttRawD_of1,hc,sub_self]
    rfl
  have he:=ttRawRealize_D_eq (ttRawOf1 F) (ttRawOf1_alt F) (fun j=>hs (j 0))
  rw [hzero] at he
  have hz:ttRawRealize (0:ttRaw m n 2)=0:=(ttRawRealizeLM m n 2).map_zero
  rw [hz] at he
  exact (smul_eq_zero.mp he).resolve_left (by simp : Δ≠0)

private theorem ttRawTo1_closed (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:ttSections C E 1) (hF:ttDifferential C E 1 F=0):
    ppavRawClosed1 (ttRawTo1 (ttRawExtract F.val)):=by
  intro a b v
  have hD:ttD F.val=0:=congrArg Subtype.val hF
  have h:=ttRawExtract_D_eq F.val F.property.1
  rw [hD,show Δ • (0:ttForm 3 m n 2)=0 from by
    funext y i j
    change Δ • (0:Alt 2 PV)=0
    ext x
    simp [ContinuousAlternatingMap.smul_apply]] at h
  have hz:ttRawExtract (0:ttForm 3 m n 2)=0:=(ttRawExtractLM m n 2).map_zero
  rw [hz] at h
  have he:=congrFun (congrFun h.symm (![a,b])) v
  rw [←ttRawOf1_to1 (ttRawExtract F.val),ttRawD_of1] at he
  exact sub_eq_zero.mp he

private theorem ttRawSection2_closed (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:Fin 3→Fin 3→PV→Matrix (Fin m) (Fin n) ℂ) (hs:∀ a b i j,ContDiff ℝ ∞ (fun v=>F a b v i j)) (ha:ppavRawAlt2 F)
    (hd:ttRawDeck C E (ttRawOf2 F)) (hc:ppavRawClosed2 F):
    ttDifferential C E 2 (ttRawSection2 C E F hs ha hd)=0:=by
  apply Subtype.ext
  change ttD (ttRawRealize (ttRawOf2 F))=0
  have hzero:ttRawD (ttRawOf2 F)=0:=by funext j v;exact (ttRawD_of2 F j v).trans (hc _ _ _ v)
  have he:=ttRawRealize_D_eq (ttRawOf2 F) (ttRawOf2_alt F ha) (fun j=>hs (j 0) (j 1))
  rw [hzero] at he
  have hz:ttRawRealize (0:ttRaw m n 3)=0:=(ttRawRealizeLM m n 3).map_zero
  rw [hz] at he
  exact (smul_eq_zero.mp he).resolve_left (by simp : Δ≠0)

private theorem ttRawTo2_closed (C:HolomorphicCocycle L₀ (Fin m)) (E:HolomorphicCocycle L₀ (Fin n))
    (F:ttHomClosed C E 1):ppavRawClosed2 (ttRawTo2 (ttRawExtract F.val.val)):=by
  intro a b c v
  have hD:ttD F.val.val=0:=congrArg Subtype.val F.property
  have h:=ttRawExtract_D_eq F.val.val F.val.property.1
  rw [hD,show Δ • (0:ttForm 3 m n 3)=0 from by
    funext y i j
    change Δ • (0:Alt 3 PV)=0
    ext x
    simp [ContinuousAlternatingMap.smul_apply]] at h
  have hz:ttRawExtract (0:ttForm 3 m n 3)=0:=(ttRawExtractLM m n 3).map_zero
  rw [hz] at h
  have he:=congrFun (congrFun h.symm (![a,b,c])) v
  rw [←ttRawOf2_to2 (ttRawExtract F.val.val),ttRawD_of2] at he
  exact he

end
end TruthMines.Results.WeakSemiregularityObstruction
