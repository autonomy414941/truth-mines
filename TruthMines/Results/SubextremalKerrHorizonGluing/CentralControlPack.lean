module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ClosedQuietCap
public import TruthMines.Results.SubextremalKerrHorizonGluing.ReservoirWindows

/-!
# A fixed separated schedule of fourteen actual windows

Ten primary/correction windows are followed by four optical
reservoir windows. The early and late reservoir times straddle
a single common potential coefficient on both charts.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def localCenter (b : Bool) (j : Fin 5) : ℝ := if b then 5+j.val else j.val

def earlyCenter (b : Bool) : ℝ := if b then 11 else 10

def lateCenter (b : Bool) : ℝ := if b then 13 else 12

def localIndex (b : Bool) (j : Fin 5) : Fin 10 :=
  if b then Fin.natAdd 5 j else Fin.castAdd 5 j

def reserveIndex (b : Bool) (j : Fin 2) : Fin 4 :=
  if b then Fin.natAdd 2 j else Fin.castAdd 2 j

def primaryIndex (b : Bool) (j : Fin 5) : Fin 14 := Fin.castAdd 4 (localIndex b j)

def reservoirIndex (b : Bool) (j : Fin 2) : Fin 14 := Fin.natAdd 10 (reserveIndex b j)

def localArray (L : Bool→Fin 5→SphereWindow X s) : Fin 10→SphereWindow X s :=
  fun i=>Fin.addCases (m:=5) (n:=5) (motive:=fun _=>SphereWindow X s) (L false) (L true) i

def reserveArray (R : Bool→Fin 2→SphereWindow X s) : Fin 4→SphereWindow X s :=
  fun i=>Fin.addCases (m:=2) (n:=2) (motive:=fun _=>SphereWindow X s) (R false) (R true) i

def fullArray (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s) : Fin 14→SphereWindow X s :=
  fun i=>Fin.addCases (m:=10) (n:=4) (motive:=fun _=>SphereWindow X s) (localArray L) (reserveArray R) i

@[simp] lemma localArray_at (L : Bool→Fin 5→SphereWindow X s) (b : Bool) (j : Fin 5) :
    localArray L (localIndex b j)=L b j := by
  cases b
  · simp [localArray,localIndex]
  · change Fin.addCases (m:=5) (n:=5) (motive:=fun _=>SphereWindow X s) (L false) (L true) (Fin.natAdd 5 j)=_
    exact Fin.addCases_right j

@[simp] lemma fullArray_primary (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (b : Bool) (j : Fin 5) : fullArray L R (primaryIndex b j)=L b j := by
  simp [fullArray,primaryIndex]

@[simp] lemma fullArray_reservoir (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (b : Bool) (j : Fin 2) : fullArray L R (reservoirIndex b j)=R b j := by
  change Fin.addCases (m:=10) (n:=4) (motive:=fun _=>SphereWindow X s) (localArray L) (reserveArray R) (Fin.natAdd 10 (reserveIndex b j))=_
  rw [Fin.addCases_right]
  cases b
  · simp [reserveArray,reserveIndex]
  · change Fin.addCases (m:=2) (n:=2) (motive:=fun _=>SphereWindow X s) (R false) (R true) (Fin.natAdd 2 j)=_
    exact Fin.addCases_right j

lemma localArray_center (L : Bool→Fin 5→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j) (i : Fin 10) :
    (localArray L i).center=i.val := by
  refine Fin.addCases (m:=5) (n:=5) ?_ ?_ i
  · intro j; simp [localArray,localCenter,hL]
  · intro j
    change (localArray L (localIndex true j)).center=(Fin.natAdd 5 j).val
    rw [localArray_at,hL]
    simp [localCenter]
    ring

lemma natural_separation {m : ℕ} {W : Fin m→SphereWindow X s} {f : Fin m→ℕ}
    (h : ∀ i,(W i).center=f i) (hf : Function.Injective f) :
    ∀ i j,i≠j→1/2≤|(W i).center-(W j).center| := by
  intro i j hij
  rw [h i,h j]
  have hn : f i≠f j := fun he=>hij (hf he)
  rcases lt_or_gt_of_ne hn with he|he
  · have hd : (f i:ℝ)+1≤f j := by exact_mod_cast Nat.succ_le_of_lt he
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hd : (f j:ℝ)+1≤f i := by exact_mod_cast Nat.succ_le_of_lt he
    rw [abs_of_nonneg (by linarith)]
    linarith

def localPack (L : Bool→Fin 5→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j) : WindowPack X s 10 :=
  ⟨localArray L,natural_separation (localArray_center L hL) Fin.val_injective⟩

def fullCenterIndex : Fin 14→Fin 14 := ![0,1,2,3,4,5,6,7,8,9,10,12,11,13]

lemma fullCenterIndex_injective : Function.Injective fullCenterIndex := by decide

lemma fullArray_center (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (i : Fin 14) :
    (fullArray L R i).center=(fullCenterIndex i).val := by
  fin_cases i <;>
    simp [fullArray,localArray,reserveArray,Fin.addCases,localCenter,earlyCenter,lateCenter,reservoirCenter,
      fullCenterIndex,hL,hR] <;> norm_num

def fullPack (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) : WindowPack X s 14 :=
  ⟨fullArray L R,natural_separation (fullArray_center L R hL hR)
    (Fin.val_injective.comp fullCenterIndex_injective)⟩

lemma fullPack_primary (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (b : Bool) (j : Fin 5) :
    (fullPack L R hL hR).W (primaryIndex b j)=L b j := fullArray_primary _ _ _ _

lemma fullPack_reservoir (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (b : Bool) (j : Fin 2) :
    (fullPack L R hL hR).W (reservoirIndex b j)=R b j := fullArray_reservoir _ _ _ _

lemma sum_localIndices {E : Type} [AddCommMonoid E] (f : Fin 10→E) :
    (∑ i,f i)=(∑ j,f (localIndex false j))+(∑ j,f (localIndex true j)) := by
  rw [Fin.sum_univ_add (a:=5) (b:=5) f]
  simp [localIndex]

lemma sum_fullIndices {E : Type} [AddCommMonoid E] (f : Fin 14→E) :
    (∑ i,f i)=((∑ j,f (primaryIndex false j))+(∑ j,f (primaryIndex true j)))+
      ((∑ j,f (reservoirIndex false j))+(∑ j,f (reservoirIndex true j))) := by
  change (∑ i : Fin (10+4),f i)=_
  rw [Fin.sum_univ_add (a:=10) (b:=4) f,
    Fin.sum_univ_add (a:=5) (b:=5) (fun i=>f (Fin.castAdd 4 i)),
    Fin.sum_univ_add (a:=2) (b:=2) (fun i=>f (Fin.natAdd 10 i))]
  simp [primaryIndex,reservoirIndex,localIndex,reserveIndex]

lemma localPack_bounds (L : Bool→Fin 5→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j) (i : Fin 10) :
    -1≤((localPack L hL).W i).center-1/4 ∧ ((localPack L hL).W i).center+1/4≤14 := by
  change -1≤(localArray L i).center-1/4 ∧ (localArray L i).center+1/4≤14
  rw [localArray_center L hL]
  have hi : (i.val:ℝ)<10 := by exact_mod_cast i.isLt
  have h₀ : (0:ℝ) ≤ (i.val:ℝ) := by positivity
  constructor <;> linarith

lemma fullPack_bounds (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j) (i : Fin 14) :
    -1≤((fullPack L R hL hR).W i).center-1/4 ∧ ((fullPack L R hL hR).W i).center+1/4≤14 := by
  change -1≤(fullArray L R i).center-1/4 ∧ (fullArray L R i).center+1/4≤14
  rw [fullArray_center L R hL hR]
  have hi : ((fullCenterIndex i).val:ℝ)≤13 := by exact_mod_cast Nat.le_of_lt_succ (fullCenterIndex i).isLt
  have h₀ : (0:ℝ)≤(fullCenterIndex i).val := by positivity
  constructor <;> linarith

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
