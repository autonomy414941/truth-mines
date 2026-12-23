module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWNonseparatedSuffixProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWMacroDirectionsProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWMacroZeroPropagationProbe

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWMacroDirections OSWMacroZeroPropagation OSWNonseparatedSuffix

namespace OSWMacroLocalSupport

variable {n : ℕ}

def collapseSlot (i : Fin (n+2)) (hi : i.val+1 < n+2) (r : Fin (n+2)) : Fin (n+1) :=
  ⟨if r.val ≤ i.val then r.val else r.val-1, by split <;> omega⟩

def expandSlot (i : Fin (n+2)) (k : Fin (n+1)) : Fin (n+2) :=
  ⟨if k.val ≤ i.val then k.val else k.val+1, by split <;> omega⟩

def liftMacro (i : Fin (n+2)) (hi : i.val+1 < n+2) : Tuples (n+1) →L[ℝ] Tuples (n+2) :=
  ContinuousLinearMap.pi (fun r=>ContinuousLinearMap.proj (collapseSlot i hi r))

@[simp] theorem liftMacro_apply (i : Fin (n+2)) (hi : i.val+1 < n+2) (a : Tuples (n+1)) (r : Fin (n+2)) :
    liftMacro i hi a r=a (collapseSlot i hi r) := rfl

theorem liftMacro_suffix (i : Fin (n+2)) (hi : i.val+1 < n+2) (k : Fin (n+1)) (a : Euclidean4) :
    liftMacro i hi (suffixVector k a)=suffixAt (n+2) (expandSlot i k).val a := by
  funext r
  have hK : k ≤ collapseSlot i hi r ↔ (expandSlot i k).val ≤ r.val := by
    change k.val ≤ (if r.val ≤ i.val then r.val else r.val-1) ↔ (if k.val ≤ i.val then k.val else k.val+1) ≤ r.val
    split <;> split <;> omega
  simp only [liftMacro_apply,suffixVector,suffixAt,hK]

theorem expandSlot_not_second (i j : Fin (n+2)) (hj : j.val=i.val+1) (k : Fin (n+1)) :
    (expandSlot i k).val ≠ j.val := by
  change (if k.val ≤ i.val then k.val else k.val+1) ≠ j.val
  split <;> omega

theorem liftMacro_range (i j : Fin (n+2)) (hj : j.val=i.val+1) (x : Tuples (n+2))
    (hx : x i=x j) :
    ∃ a : Tuples (n+1), liftMacro i (by omega) a=x := by
  refine ⟨fun k=>x (expandSlot i k),?_⟩
  funext r
  rw [liftMacro_apply]
  by_cases h : r=j
  · subst r
    have he : expandSlot i (collapseSlot i (by omega) j)=i := by
      apply Fin.ext
      dsimp [expandSlot,collapseSlot]
      split <;> (first | omega | split <;> omega)
    rw [he,hx]
  · have hn : r.val≠j.val := fun hval=>h (Fin.ext hval)
    have he : expandSlot i (collapseSlot i (by omega) r)=r := by
      apply Fin.ext
      dsimp [expandSlot,collapseSlot]
      split <;> (first | omega | split <;> omega)
    rw [he]

/-- A pair of distinct simultaneous points extends to a simultaneous
configuration with all positions distinct; the needed change moves the
pair by one common macro translation and the other positions freely. -/
theorem simultaneous_macro_center (i j : Fin (n+2)) (hj : j.val=i.val+1)
    (X : Tuples (n+2)) (hT : X i 0=X j 0) (hne : X i≠X j) :
    ∃ (c : Tuples (n+2)) (a : Tuples (n+1)), (∀ r,c r 0=0) ∧ Function.Injective c ∧
      X+liftMacro i (by omega) a=c := by
  let d := X j-X i
  have hd : d≠0 := sub_ne_zero.mpr (Ne.symm hne)
  let c (r : Fin (n+2)) := ((r.val : ℝ)-(i.val:ℝ)) • d
  have ht (r : Fin (n+2)) : c r 0=0 := by
    have H : d 0=0 := sub_eq_zero.mpr hT.symm
    change ((r.val : ℝ)-(i.val:ℝ)) * d 0=0
    rw [H,mul_zero]
  have hiC : Function.Injective c := by
    intro r s e
    change ((r.val : ℝ)-(i.val:ℝ)) • d=((s.val:ℝ)-(i.val:ℝ)) • d at e
    have hz : ((r.val:ℝ)-(s.val:ℝ)) • d=0 := by rw [show (r.val:ℝ)-(s.val:ℝ)=((r.val:ℝ)-(i.val:ℝ))-((s.val:ℝ)-(i.val:ℝ)) by ring,sub_smul,e,sub_self]
    have hZ : (r.val:ℝ)=(s.val:ℝ) := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hd)
    exact Fin.ext (by exact_mod_cast hZ)
  have hci : c i=0 := by simp [c]
  have hcj : c j=d := by
    have hc : (j.val:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast hj
    simp [c,hc]
  have hr : (c-X) i=(c-X) j := by
    change c i-X i=c j-X j
    rw [hci,hcj]
    dsimp [d]
    abel
  obtain ⟨a,ha⟩ := liftMacro_range i j hj (c-X) hr
  refine ⟨c,a,ht,hiC,?_⟩
  rw [ha]
  abel

/-- Zero transfer from a local simultaneous patch to the neighborhood
of an arbitrary simultaneous pair, assuming the actual true suffix
direction line-uniqueness for a distribution. -/
theorem local_zero_from_macro_seed (i j : Fin (n+2)) (hj : j.val=i.val+1)
    (D : Test (n+2) →L[ℂ] ℂ)
    (hLine : ∀ (m : ℕ) (hm : m ≤ n+2), m≠j.val → ∀ (a : Euclidean4), a∈timelikeFuture →
      ∀ (f : Test (n+2)), HasCompactSupport (f : Tuples (n+2)→ℂ) →
        (∀ᶠ t : ℝ in 𝓝 0,D (shiftTest (suffixAt (n+2) m (t • a)) f)=0) →
        ∀ t : ℝ,D (shiftTest (suffixAt (n+2) m (t • a)) f)=0)
    (hSeed : ∀ (c : Tuples (n+2)), (∀ r,c r 0=0) → Function.Injective c →
      ∃ U : Set (Tuples (n+2)), IsOpen U ∧ c∈U ∧
        ∀ f : Test (n+2), tsupport (f : Tuples (n+2)→ℂ) ⊆ U → D f=0)
    (X : Tuples (n+2)) (hT : X i 0=X j 0) (hne : X i≠X j) :
    ∃ U : Set (Tuples (n+2)), IsOpen U ∧ X∈U ∧
      ∀ f : Test (n+2), HasCompactSupport (f : Tuples (n+2)→ℂ) →
      tsupport (f : Tuples (n+2)→ℂ) ⊆ U → D f=0 := by
  let A := liftMacro i (by omega : i.val+1<n+2)
  obtain ⟨c,z,hcT,hcI,hc⟩ := simultaneous_macro_center i j hj X hT hne
  obtain ⟨V,hV,hcV,hSeed⟩ := hSeed c hcT hcI
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hcV)
  refine ⟨Metric.ball X (δ/2),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),fun f hf hSub=>?_⟩
  let Φ (a : Tuples (n+1)) := D (shiftTest (A a) f)
  have hΦ : ∀ a : Tuples (n+1),Φ a=0 := by
    apply eq_zero_of_spanning_line_uniqueness (future_suffix_directions_span (n+1)) Φ
    · rintro a b ⟨k,v,hv,rfl⟩ hB s
      let m := (expandSlot i k).val
      have hm : m ≤ n+2 := (expandSlot i k).isLt.le
      have hN : m≠j.val := expandSlot_not_second i j hj k
      have hR (t : ℝ) : Φ (a+t • suffixVector k v)=
          D (shiftTest (suffixAt (n+2) m (t • v)) (shiftTest (A a) f)) := by
        dsimp only [Φ]
        rw [map_add,map_smul,shiftTest_shift,add_comm (suffixAt (n+2) m (t • v)),suffixAt_smul]
        change D (shiftTest (A a+t • liftMacro i _ (suffixVector k v)) f)=_
        rw [liftMacro_suffix]
      simp_rw [hR] at hB ⊢
      exact hLine m hm hN v hv _ (shiftTest_compact _ hf) hB s
    · let U : Set (Tuples (n+1)) := A ⁻¹' Metric.ball (A z) (δ/2)
      have hz : z∈U := Metric.mem_ball_self (by positivity)
      refine ⟨U,Metric.isOpen_ball.preimage A.continuous,⟨z,hz⟩,?_⟩
      intro a ha
      apply hSeed
      rw [shiftTest_tsupport]
      rintro _ ⟨x,hx,rfl⟩
      apply hδV
      rw [Metric.mem_ball,dist_eq_norm]
      have hDist : ‖A a-A z‖<δ/2 := by simpa only [U,mem_preimage,Metric.mem_ball,dist_eq_norm] using ha
      have hOrig : ‖x-X‖<δ/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hSub hx
      change X+A z=c at hc
      rw [←hc,show x+A a-(X+A z)=(x-X)+(A a-A z) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
  simpa only [Φ,map_zero,shiftTest_zero] using hΦ 0

end OSWMacroLocalSupport
