module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Insertion
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SingleLinkGibbs

/-!
# The single-link specification of the free plaquette law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

variable (e : LinkZ4) {N : ℕ}

/-- A canonical infinite square for each of the six incident faces. -/
def incidentSquare (a : Incident.Face e) : Square :=
  ⟨(Incident.anchor e a, Incident.lo e a, Incident.hi e a), Incident.ordered e a⟩

def incidentSet : Finset Square := Finset.univ.image (incidentSquare e)

theorem incident_injective : Function.Injective (incidentSquare e) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ h
  have hl : min e.2 j.val = min e.2 k.val := congrArg Square.first h
  have hh : max e.2 j.val = max e.2 k.val := congrArg Square.second h
  have hjk : j = k := by
    apply Subtype.ext
    simp only [min_def, max_def] at hl hh
    split_ifs at hl hh <;> omega
  subst k
  have ha : Incident.anchor e (j,b) j.val = Incident.anchor e (j,c) j.val :=
    congrArg (fun p : Square => p.corner j.val) h
  cases b <;> cases c <;> first | rfl | simp [Incident.anchor] at ha
  omega

private theorem either_corner (j : {k : Fin 4 // k ≠ e.2}) {x : SiteZ4}
    (h : x = e.1 ∨ shiftSiteZ4 x j.val = e.1) :
    ∃ b, Incident.anchor e (j,b) = x := by
  rcases h with rfl | h
  · exact ⟨false,rfl⟩
  refine ⟨true, ?_⟩
  have he := (Incident.anchor_back e j).trans h.symm
  simp only [shift_eq] at he
  exact add_right_cancel he

theorem off_incident (p : Square) (hp : p ∉ incidentSet e)
    (u v : InfiniteGaugeConfig N) (h : ∀ l, l ≠ e → u l = v l) :
    p.energy u = p.energy v := by
  rcases p with ⟨⟨x,j,k⟩, hjk⟩
  change j < k at hjk
  have h1 (y : SiteZ4) (hy : y = x ∨ y = shiftSiteZ4 x k) : (y,j) ≠ e := by
    intro he
    have hd := congrArg Prod.snd he
    change j = e.2 at hd
    subst j
    have hbase : y = e.1 := congrArg Prod.fst he
    obtain ⟨b,hb⟩ := either_corner e (x := x) ⟨k,hjk.ne'⟩ (hy.elim
      (fun h' => .inl (h'.symm.trans hbase)) (fun h' => .inr (h'.symm.trans hbase)))
    exact hp (Finset.mem_image.mpr ⟨(⟨k,hjk.ne'⟩,b), Finset.mem_univ _,
      Subtype.ext (Prod.ext hb (Prod.ext (min_eq_left hjk.le) (max_eq_right hjk.le)))⟩)
  have h2 (y : SiteZ4) (hy : y = x ∨ y = shiftSiteZ4 x j) : (y,k) ≠ e := by
    intro he
    have hd := congrArg Prod.snd he
    change k = e.2 at hd
    subst k
    have hbase : y = e.1 := congrArg Prod.fst he
    obtain ⟨b,hb⟩ := either_corner e (x := x) ⟨j,hjk.ne⟩ (hy.elim
      (fun h' => .inl (h'.symm.trans hbase)) (fun h' => .inr (h'.symm.trans hbase)))
    exact hp (Finset.mem_image.mpr ⟨(⟨j,hjk.ne⟩,b), Finset.mem_univ _,
      Subtype.ext (Prod.ext hb (Prod.ext (min_eq_right hjk.le) (max_eq_left hjk.le)))⟩)
  change cost x j k u = cost x j k v
  simp only [cost, infinitePlaquetteHolonomy, h _ (h1 x (Or.inl rfl)), h _ (h1 _ (Or.inr rfl)),
    h _ (h2 x (Or.inl rfl)), h _ (h2 _ (Or.inr rfl))]

/-- Cancelling the local energy leaves a weight independent of one link.
Only the six incident plaquettes need to be present. -/
theorem logWeight_cancel {S : Finset Square} (hS : incidentSet e ⊆ S)
    (β : ℝ) (u v : InfiniteGaugeConfig N) (h : ∀ l, l ≠ e → u l = v l) :
    logWeight S β u - linkEnergy β e u = logWeight S β v - linkEnergy β e v := by
  have he : logWeight S β u - logWeight S β v = linkEnergy β e u - linkEnergy β e v := by
    unfold logWeight linkEnergy
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Eq.trans ?_ (Finset.sum_subset hS ?_)
    · rw [incidentSet, Finset.sum_image (incident_injective e).injOn]
      rfl
    · intro p _ hp
      rw [off_incident e p hp u v h, sub_self]
  linarith

end TruthMines.LatticeSpectralCondition.Wilson
