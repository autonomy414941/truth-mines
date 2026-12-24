module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.GaugeSectors
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Complementary cells and discrete Stokes duality

Pairing a cell with the complementary dual cell requires a shift in the
included coordinates. The resulting finite pairing satisfies the exact
cochain Stokes identity, also for degenerate period lengths.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux

variable {L : Fin 4 → ℕ}

/-- Translate by one step in every selected axis. -/
def translateAxes (I : Finset (Fin 4)) : Site4D L ≃ Site4D L where
  toFun x i := if i ∈ I then x i+1 else x i
  invFun x i := if i ∈ I then x i-1 else x i
  left_inv x := by funext i; by_cases h : i ∈ I <;> simp [h]
  right_inv x := by funext i; by_cases h : i ∈ I <;> simp [h]

private theorem translateAxes_delete {I : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ I)
    (x : Site4D L) : translateAxes I x = translateAxes (I.erase i) (shiftSite x i) := by
  funext j
  by_cases hj : j=i
  · subst hj; simp [translateAxes,hi,shiftSite]
  · simp [translateAxes,shiftSite,Finset.mem_erase,hj,Function.update_of_ne hj]

private theorem translateAxes_delete' {I : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ I)
    (x : Site4D L) : translateAxes I x = shiftSite (translateAxes (I.erase i) x) i := by
  funext j
  by_cases hj : j=i
  · subst hj; simp [translateAxes,shiftSite,hi]
  · simp [translateAxes,shiftSite,Finset.mem_erase,hj,Function.update_of_ne hj]

private theorem compl_erase_erase {I : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ I) :
    ((I.erase i)ᶜ).erase i = Iᶜ := by
  ext j
  by_cases h : j=i
  · subst h; simp [hi]
  · simp [Finset.mem_erase,h]

/-- Reindex an incident cell and deleted axis by the smaller cell and the
missing axis. -/
private theorem sum_incidence (F : Finset (Fin 4) → Fin 4 → Bool) :
    (∑ I : Finset (Fin 4), ∑ i ∈ I, F (I.erase i) i) =
      ∑ K : Finset (Fin 4), ∑ i ∈ Kᶜ, F K i := by
  classical
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    simp
  · intro a ha b hb e
    have ha' := (Finset.mem_sigma.mp ha).2
    have hb' := (Finset.mem_sigma.mp hb).2
    obtain ⟨I,i⟩ := a
    obtain ⟨J,j⟩ := b
    have ee : i=j := congrArg Sigma.snd e
    subst j
    have ef : I.erase i=J.erase i := congrArg Sigma.fst e
    have eg := congrArg (insert i) ef
    rw [Finset.insert_erase ha',Finset.insert_erase hb'] at eg
    change I=J at eg
    subst J
    rfl
  · intro a ha
    have hn : a.2 ∉ a.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp ha).2
    refine ⟨⟨insert a.2 a.1,a.2⟩,by simp,?_⟩
    simp [Finset.erase_insert hn]
  · intro a ha
    rfl

variable [∀ i, NeZero (L i)]

/-- Complementary dual-cell pairing, summed over the actual physical cells
in all degrees. Homogeneous cochains pair in complementary degrees. -/
noncomputable def cellPair (f g : Form L) : Bool :=
  ∑ I : Finset (Fin 4), ∑ x : Site4D L, f I x * g Iᶜ (translateAxes I x)

theorem cellPair_add_left (f g h : Form L) :
    cellPair (f+g) h = cellPair f h+cellPair g h := by
  simp [cellPair,add_mul,Finset.sum_add_distrib]

theorem cellPair_add_right (f g h : Form L) :
    cellPair f (g+h) = cellPair f g+cellPair f h := by
  simp [cellPair,mul_add,Finset.sum_add_distrib]

theorem cellPair_zero_right (f : Form L) : cellPair f 0 = 0 := by simp [cellPair]

/-- Discrete integration by parts on the entire periodic cubical complex. -/
theorem cellPair_delta (f g : Form L) : cellPair (delta f) g=cellPair f (delta g) := by
  unfold cellPair delta
  simp_rw [axisDiff,Finset.sum_mul,add_mul]
  calc
    _ = ∑ I : Finset (Fin 4), ∑ i ∈ I, ∑ x : Site4D L,
      (f (I.erase i) (shiftSite x i) * g Iᶜ (translateAxes I x) +
        f (I.erase i) x * g Iᶜ (translateAxes I x)) := by
          apply Finset.sum_congr rfl
          intro I _
          rw [Finset.sum_comm]
    _ = ∑ I : Finset (Fin 4), ∑ i ∈ I, ∑ x : Site4D L,
      f (I.erase i) x * (g ((I.erase i)ᶜ.erase i) (shiftSite (translateAxes (I.erase i) x) i) +
        g ((I.erase i)ᶜ.erase i) (translateAxes (I.erase i) x)) := by
          apply Finset.sum_congr rfl
          intro I _
          apply Finset.sum_congr rfl
          intro i hi
          rw [compl_erase_erase hi]
          simp_rw [mul_add,Finset.sum_add_distrib]
          rw [add_comm]
          congr 1
          · apply Finset.sum_congr rfl
            intro x _
            rw [translateAxes_delete' hi]
          · calc
              _ = ∑ x : Site4D L,
                  f (I.erase i) (shiftEquiv i x) * g Iᶜ (translateAxes (I.erase i) (shiftEquiv i x)) := by
                    apply Finset.sum_congr rfl
                    intro x _
                    rw [translateAxes_delete hi]
                    rfl
              _ = _ := (shiftEquiv i).sum_comp (fun x : Site4D L =>
                f (I.erase i) x * g Iᶜ (translateAxes (I.erase i) x))
    _ = ∑ K : Finset (Fin 4), ∑ i ∈ Kᶜ, ∑ x : Site4D L,
      f K x * (g (Kᶜ.erase i) (shiftSite (translateAxes K x) i) +
        g (Kᶜ.erase i) (translateAxes K x)) :=
          sum_incidence (fun K i => ∑ x : Site4D L,
            f K x * (g (Kᶜ.erase i) (shiftSite (translateAxes K x) i) +
              g (Kᶜ.erase i) (translateAxes K x)))
    _ = _ := by
          apply Finset.sum_congr rfl
          intro K _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]

/-- Complementary-cell permutation in the direction from dual to primal
coefficients. -/
def dualCells (f : Form L) : Form L :=
  fun I x => f Iᶜ (translateAxes I x)

/-- Its inverse permutation, including the essential inverse translation. -/
def primalCells (f : Form L) : Form L :=
  fun I x => f Iᶜ ((translateAxes Iᶜ).symm x)

theorem primal_dualCells (f : Form L) : primalCells (dualCells f)=f := by
  funext I x
  simp [primalCells,dualCells]

theorem dual_primalCells (f : Form L) : dualCells (primalCells f)=f := by
  funext I x
  simp [primalCells,dualCells]

theorem homogeneous_dualCells {f : Form L} (hf : homogeneous 2 f) :
    homogeneous 2 (dualCells f) := by
  intro I x h
  have hc : Iᶜ.card ≠ 2 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ I
    simp at this
    omega
  exact hf _ _ hc

theorem homogeneous_primalCells {f : Form L} (hf : homogeneous 2 f) :
    homogeneous 2 (primalCells f) := by
  intro I x h
  have hc : Iᶜ.card ≠ 2 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ I
    simp at this
    omega
  exact hf _ _ hc

/-- Restriction of a cubical cochain to the physical plaquettes. -/
def readFace (f : Form L) : Plaquette4D L → Bool :=
  fun p => f (planeAxesSet (plaquetteEquiv p).2) p.1.1

private theorem faceForm_readFace {f : Form L} (hf : homogeneous 2 f) :
    faceForm (readFace f) = f := by
  apply homogeneous_face_eq (homogeneous_faceForm _) hf
  intro x p
  rw [faceForm_plane]
  rfl

/-- The exact plaquette permutation from original faces to dual faces. -/
def dualFaceEquiv : (Plaquette4D L → Bool) ≃ (Plaquette4D L → Bool) where
  toFun u := readFace (primalCells (faceForm u))
  invFun v := readFace (dualCells (faceForm v))
  left_inv u := by
    apply faceForm_injective
    rw [faceForm_readFace (homogeneous_dualCells (homogeneous_faceForm _)),
      faceForm_readFace (homogeneous_primalCells (homogeneous_faceForm _)),dual_primalCells]
  right_inv v := by
    apply faceForm_injective
    rw [faceForm_readFace (homogeneous_primalCells (homogeneous_faceForm _)),
      faceForm_readFace (homogeneous_dualCells (homogeneous_faceForm _)),primal_dualCells]

theorem faceForm_dualFace (u : Plaquette4D L → Bool) :
    faceForm (dualFaceEquiv u) = primalCells (faceForm u) := by
  change faceForm (readFace (primalCells (faceForm u))) = primalCells (faceForm u)
  exact faceForm_readFace (homogeneous_primalCells (homogeneous_faceForm u))

theorem faceForm_primalFace (v : Plaquette4D L → Bool) :
    faceForm ((dualFaceEquiv (L:=L)).symm v) = dualCells (faceForm v) := by
  change faceForm (readFace (dualCells (faceForm v))) = dualCells (faceForm v)
  exact faceForm_readFace (homogeneous_dualCells (homogeneous_faceForm v))

/-- Evaluate the complementary pairing in the actual link index type. -/
theorem cellPair_link (u : Link4D L → Bool) (g : Form L) :
    cellPair (linkForm u) g =
      ∑ p : Link4D L, u p * g ({p.2}ᶜ) (translateAxes {p.2} p.1) := by
  classical
  unfold cellPair linkForm
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ I : Finset (Fin 4), ∑ i : Fin 4, ∑ x : Site4D L,
      (if I={i} then u (x,i) else 0) * g Iᶜ (translateAxes I x) := by
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin 4, ∑ x : Site4D L, ∑ I : Finset (Fin 4),
      (if I={i} then u (x,i) else 0) * g Iᶜ (translateAxes I x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin 4, ∑ x : Site4D L,
      u (x,i) * g ({i}ᶜ) (translateAxes {i} x) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single {i}]
        · simp
        · intro J _ h
          simp [h]
        · simp
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_comm]

/-- Evaluate the complementary pairing in the actual plaquette index type. -/
theorem cellPair_face (u : Plaquette4D L → Bool) (g : Form L) :
    cellPair (faceForm u) g =
      ∑ p : Plaquette4D L, u p * dualCells g (planeAxesSet (plaquetteEquiv p).2) p.1.1 := by
  classical
  unfold cellPair faceForm
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ I : Finset (Fin 4), ∑ p : PlaneAxes, ∑ x : Site4D L,
      (if I=planeAxesSet p then u (plaquette x p) else 0) * g Iᶜ (translateAxes I x) := by
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.sum_comm]
    _ = ∑ p : PlaneAxes, ∑ x : Site4D L, ∑ I : Finset (Fin 4),
      (if I=planeAxesSet p then u (plaquette x p) else 0) * g Iᶜ (translateAxes I x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
    _ = ∑ p : PlaneAxes, ∑ x : Site4D L,
      u (plaquette x p) * g ((planeAxesSet p)ᶜ) (translateAxes (planeAxesSet p) x) := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single (planeAxesSet p)]
        · simp
        · intro J _ h
          simp [h]
        · simp
    _ = _ := by
        rw [← (plaquetteEquiv (L:=L)).symm.sum_comp (fun p => u p * dualCells g (planeAxesSet (plaquetteEquiv p).2) p.1.1),
          Fintype.sum_prod_type,Finset.sum_comm]
        rfl

/-- Nondegeneracy on the complementary three-cell space. -/
theorem cellPair_link_nondegenerate {g : Form L} (hg : homogeneous 3 g)
    (h : ∀ u : Link4D L → Bool, cellPair (linkForm u) g=0) : g=0 := by
  classical
  funext I x
  by_cases hI : I.card=3
  · have hc : Iᶜ.card=1 := by rw [Finset.card_compl,Fintype.card_fin,hI]
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    have he : ({i} : Finset (Fin 4))ᶜ=I := by rw [← hi,compl_compl]
    let p : Link4D L := ((translateAxes {i}).symm x,i)
    have e := h (fun q => if q=p then 1 else 0)
    rw [cellPair_link,Finset.sum_eq_single p] at e
    · simpa [p,he] using e
    · intro q _ hq
      simp [hq]
    · simp
  · exact hg _ _ hI

/-- A plaquette expansion term survives summation over all link characters
exactly when its complementary dual field is a closed cubical two-cochain. -/
theorem dualFace_closed_iff (u : Plaquette4D L → Bool) :
    delta (faceForm (dualFaceEquiv u))=0 ↔
      ∀ v : Link4D L → Bool, (∑ p : Plaquette4D L, boundarySign v p*u p)=0 := by
  have e (v : Link4D L → Bool) :
      cellPair (delta (linkForm v)) (faceForm (dualFaceEquiv u)) =
        ∑ p : Plaquette4D L, boundarySign v p*u p := by
    rw [delta_linkForm,cellPair_face,faceForm_dualFace,dual_primalCells]
    apply Finset.sum_congr rfl
    intro p _
    rw [faceForm_plane]
    rfl
  constructor
  · intro h v
    rw [← e v,cellPair_delta,h,cellPair_zero_right]
  · intro h
    apply cellPair_link_nondegenerate (homogeneous_delta (homogeneous_faceForm _))
    intro v
    rw [← cellPair_delta,e,h]

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
