module

public import TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes.OpenCubeGraph
public import TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes.CubeCharacterActivity
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase-blind character-polymer obstruction

A phase-blind zero-free criterion must imply nonvanishing for every
finite restriction and every choice of weights bounded by the given
moduli. Adding incompatibilities cannot turn a negative restricted
partition at negative real weights into a phase-blind zero-free region.
The integer numerators in the two final reductions are independently
checked by the accompanying exact certificate; no numerical fact is
introduced as a Lean axiom.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes

open Finset TruthMines.Core.Probability.StatMech

variable {P : Type*}

/-- The real necessary zero-free property of any criterion which is
insensitive to phases and valid throughout the activity polydisc.
It includes all finite restrictions and all bounded real weights. -/
def RealPhaseBlindZeroFree (G : SimpleGraph P) (r : P → ℝ) : Prop :=
  ∀ (Λ : Finset P) (w : P → ℝ), (∀ x, |w x| ≤ r x) → polymerPartition G Λ w ≠ 0

/-- An injective restriction of a polymer system has exactly the
partition of the corresponding finite subset of the ambient system. -/
theorem polymerPartition_map_embedding {Q K : Type*} [CommSemiring K]
    (G : SimpleGraph Q) (e : P ↪ Q) (Λ : Finset P) (w : Q → K) :
    polymerPartition (G.comap e) Λ (w ∘ e) = polymerPartition G (Λ.map e) w := by
  classical
  induction Λ using Finset.strongInduction with
  | _ Λ ih =>
    obtain rfl | ⟨x,hx⟩ := Λ.eq_empty_or_nonempty
    · simp
    let U := Λ.erase x
    let A := U.filter (fun y => ¬ (G.comap e).Adj x y)
    have hU : U ⊂ Λ := erase_ssubset hx
    have hA : A ⊂ Λ := (filter_subset _ _).trans_ssubset hU
    have hxU : x ∉ U := notMem_erase _ _
    have hxM : e x ∉ U.map e := by simpa using hxU
    have hL : insert x U = Λ := insert_erase hx
    have hF : (U.map e).filter (fun y => ¬G.Adj (e x) y) = A.map e := by
      rw [filter_map]; rfl
    have hrec := polymerPartition_insert (G := G.comap e) hxU (w ∘ e)
    have hrec' := polymerPartition_insert (G := G) hxM w
    rw [hL] at hrec
    rw [← map_insert, hL, hF] at hrec'
    rw [hrec, hrec']
    change polymerPartition (G.comap e) U (w ∘ e) +
      w (e x) * polymerPartition (G.comap e) A (w ∘ e) =
        polymerPartition G (U.map e) w + w (e x) * polymerPartition G (A.map e) w
    rw [ih U hU, ih A hA]

/-- Full zero-free activity polydisc, for all finite restrictions. -/
def PhaseBlindZeroFree (G : SimpleGraph P) (r : P → ℝ) : Prop :=
  ∀ (Λ : Finset P) (w : P → ℂ), (∀ x, ‖w x‖ ≤ r x) → polymerPartition G Λ w ≠ 0

theorem PhaseBlindZeroFree.real (G : SimpleGraph P) {r : P → ℝ}
    (h : PhaseBlindZeroFree G r) : RealPhaseBlindZeroFree G r := by
  intro Λ w hw hz
  have hC := h Λ (fun x => (w x : ℂ)) (by simpa [Complex.norm_real] using hw)
  apply hC
  change polymerPartition G Λ (fun x => Complex.ofRealHom (w x)) = 0
  rw [← map_polymerPartition (G := G) Complex.ofRealHom Λ w, hz]
  simp

/-- A phase-blind region restricts to every injectively embedded
subsystem. The external activities are set to zero. -/
theorem PhaseBlindZeroFree.comap {Q : Type*} (G : SimpleGraph Q)
    {r : Q → ℝ} (h : PhaseBlindZeroFree G r) (hr : ∀ x, 0 ≤ r x)
    (e : P ↪ Q) : PhaseBlindZeroFree (G.comap e) (r ∘ e) := by
  classical
  intro Λ w hw
  let v : Q → ℂ := Function.extend e w (fun _ => 0)
  have hve (x : P) : v (e x) = w x := e.injective.extend_apply w _ x
  have hv (y : Q) : ‖v y‖ ≤ r y := by
    by_cases he : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := he
      rw [hve]
      exact hw x
    · have hz : v y = 0 := Function.extend_apply' w (fun _ => 0) y he
      rw [hz,norm_zero]
      exact hr y
  have hfun : w = v ∘ e := funext fun x => (hve x).symm
  rw [hfun, polymerPartition_map_embedding]
  exact h _ _ hv

theorem PhaseBlindZeroFree.mono {G : SimpleGraph P} {r s : P → ℝ}
    (h : PhaseBlindZeroFree G r) (hs : ∀ x, s x ≤ r x) :
    PhaseBlindZeroFree G s :=
  fun Λ w hw => h Λ w (fun x => (hw x).trans (hs x))

theorem phaseBlindZeroFree_of_dobrushin (G : SimpleGraph P) {w : P → ℂ}
    {μ : P → ℝ} (h : DobrushinCondition G w μ) :
    PhaseBlindZeroFree G (fun x => ‖w x‖) :=
  fun Λ _ hv => (h.mono hv).partition_ne_zero Λ

theorem phaseBlindZeroFree_of_koteckyPreiss (G : SimpleGraph P) {w : P → ℂ}
    {a : P → ℝ} (h : KoteckyPreissCondition G w a) :
    PhaseBlindZeroFree G (fun x => ‖w x‖) :=
  phaseBlindZeroFree_of_dobrushin G h.dobrushinCondition

theorem realPhaseBlindZeroFree_of_dobrushin (G : SimpleGraph P) {w : P → ℝ}
    {μ : P → ℝ} (h : DobrushinCondition G w μ) :
    RealPhaseBlindZeroFree G (fun x => |w x|) := by
  intro Λ v hv
  exact (h.mono (by simpa only [Real.norm_eq_abs] using hv)).partition_ne_zero Λ

theorem realPhaseBlindZeroFree_of_koteckyPreiss (G : SimpleGraph P) {w : P → ℝ}
    {a : P → ℝ} (h : KoteckyPreissCondition G w a) :
    RealPhaseBlindZeroFree G (fun x => |w x|) :=
  realPhaseBlindZeroFree_of_dobrushin G h.dobrushinCondition

def negPartition (G : SimpleGraph P) (r : P → ℝ) (Λ : Finset P) : ℝ :=
  polymerPartition G Λ (fun x => -r x)

open Classical in
private theorem negPartition_insert (G : SimpleGraph P) (r : P → ℝ)
    {Λ : Finset P} {x : P} (hx : x ∉ Λ) :
    negPartition G r (insert x Λ) =
      negPartition G r Λ - r x * negPartition G r {y ∈ Λ | ¬G.Adj x y} := by
  classical
  rw [negPartition, polymerPartition_insert hx]
  simp only [negPartition, neg_mul, sub_eq_add_neg]

/-- Nonvanishing on the real sub-polydisc gives positivity for every
restriction at the negative real endpoint. This follows from the actual
finite partition polynomial along the segment from zero weight. -/
theorem negPartition_pos_of_phaseBlind (G : SimpleGraph P) {r s : P → ℝ}
    (hn : ∀ x, 0 ≤ s x) (hle : ∀ x, s x ≤ r x)
    (h : RealPhaseBlindZeroFree G r) (Λ : Finset P) :
    0 < negPartition G s Λ := by
  classical
  let f : ℝ → ℝ := fun t => polymerPartition G Λ (fun x => -(t*s x))
  have hf : Continuous f := by
    unfold f polymerPartition
    exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => by fun_prop
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = negPartition G s Λ := by simp [f, negPartition]
  by_contra! hh
  have hz : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0,hf1]; exact ⟨hh,by norm_num⟩
  obtain ⟨t,ht,ht0⟩ := (intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hf.continuousOn) hz
  have hw (x : P) : |-(t*s x)| ≤ r x := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg ht.1 (hn x))]
    exact (mul_le_of_le_one_left (hn x) ht.2).trans (hle x)
  exact h Λ _ hw ht0

/-- All-restriction positivity at negative weights gives antitonicity
of a partition under enlarging the finite vertex set. -/
private theorem negPartition_antitone (G : SimpleGraph P) (r : P → ℝ)
    (hn : ∀ x, 0 ≤ r x) (hp : ∀ Λ, 0 < negPartition G r Λ)
    {A B : Finset P} (hAB : A ⊆ B) :
    negPartition G r B ≤ negPartition G r A := by
  classical
  induction B using Finset.strongInduction generalizing A with
  | _ B ih =>
    by_cases he : A = B
    · rw [he]
    have hlt : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB,he⟩
    obtain ⟨x,hx,hxn⟩ := exists_of_ssubset hlt
    have hA : A ⊆ B.erase x := fun y hy =>
      mem_erase.mpr ⟨fun h => hxn (h ▸ hy),hAB hy⟩
    have heq := negPartition_insert G r (notMem_erase x B)
    rw [insert_erase hx] at heq
    rw [heq]
    exact (sub_le_self _ (mul_nonneg (hn x) (hp _).le)).trans
      (ih _ (erase_ssubset hx) hA)

/-- Incompatibility-edge monotonicity of the negative-activity positivity
region (the finite hard-core specialization of Scott--Sokal).
More incompatibilities impose a stronger all-restriction requirement.
The proof is by deletion ratios, expressed without division. -/
theorem negPartition_pos_of_graph_le {G H : SimpleGraph P} (hGH : G ≤ H)
    (r : P → ℝ) (hn : ∀ x, 0 ≤ r x)
    (hp : ∀ Λ : Finset P, 0 < negPartition H r Λ) :
    ∀ Λ : Finset P, 0 < negPartition G r Λ := by
  classical
  have hanti := fun {A B : Finset P} (hAB : A ⊆ B) =>
    negPartition_antitone H r hn hp hAB
  have haux (Λ : Finset P) :
      0 < negPartition G r Λ ∧
        ∀ A ⊆ Λ, negPartition G r A * negPartition H r Λ ≤
          negPartition H r A * negPartition G r Λ := by
    induction Λ using Finset.strongInduction with
    | _ Λ ih =>
      by_cases hΛ : Λ = ∅
      · subst Λ
        simp [negPartition]
      have hstep (x : P) (hx : x ∈ Λ) :
          negPartition G r (Λ.erase x) * negPartition H r Λ ≤
            negPartition H r (Λ.erase x) * negPartition G r Λ := by
        let U := Λ.erase x
        let KG := U.filter (fun y => ¬ G.Adj x y)
        let KH := U.filter (fun y => ¬ H.Adj x y)
        have hU : U ⊂ Λ := erase_ssubset hx
        have hKG : KG ⊆ U := filter_subset _ _
        have hKHKG : KH ⊆ KG := fun y hy => by
          obtain ⟨hyU,hyH⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hyU,fun hyG => hyH (hGH hyG)⟩
        have hpgU := (ih U hU).1
        have hratio := (ih U hU).2 KG hKG
        have hcmp : negPartition G r KG * negPartition H r U ≤
            negPartition H r KH * negPartition G r U :=
          hratio.trans (mul_le_mul_of_nonneg_right (hanti hKHKG) hpgU.le)
        have hGrec := negPartition_insert G r (notMem_erase x Λ)
        have hHrec := negPartition_insert H r (notMem_erase x Λ)
        rw [insert_erase hx] at hGrec hHrec
        change negPartition G r Λ = negPartition G r U - r x * negPartition G r KG at hGrec
        change negPartition H r Λ = negPartition H r U - r x * negPartition H r KH at hHrec
        change negPartition G r U * negPartition H r Λ ≤
          negPartition H r U * negPartition G r Λ
        rw [hGrec,hHrec]
        nlinarith only [mul_le_mul_of_nonneg_left hcmp (hn x)]
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hΛ
      have hUpos := (ih (Λ.erase x) (erase_ssubset hx)).1
      have hΛpos : 0 < negPartition G r Λ :=
        pos_of_mul_pos_right ((mul_pos hUpos (hp Λ)).trans_le (hstep x hx)) (hp _).le
      refine ⟨hΛpos,fun A hA => ?_⟩
      by_cases he : A = Λ
      · rw [he,mul_comm]
      obtain ⟨y,hy,hyn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hA,he⟩)
      let U := Λ.erase y
      have hAU : A ⊆ U := fun z hz => mem_erase.mpr ⟨fun h => hyn (h ▸ hz),hA hz⟩
      have hsmall := (ih U (erase_ssubset hy)).2 A hAU
      have hlarge : negPartition G r U * negPartition H r Λ ≤
            negPartition H r U * negPartition G r Λ := hstep y hy
      apply le_of_mul_le_mul_right _ (hp U)
      calc
        (negPartition G r A * negPartition H r Λ) * negPartition H r U =
            (negPartition G r A * negPartition H r U) * negPartition H r Λ := by ring
        _ ≤ (negPartition H r A * negPartition G r U) * negPartition H r Λ :=
          mul_le_mul_of_nonneg_right hsmall (hp _).le
        _ = negPartition H r A * (negPartition G r U * negPartition H r Λ) := by ring
        _ ≤ negPartition H r A * (negPartition H r U * negPartition G r Λ) :=
          mul_le_mul_of_nonneg_left hlarge (hp _).le
        _ = (negPartition H r A * negPartition G r Λ) * negPartition H r U := by ring
  exact fun Λ => (haux Λ).1

/-- A single negative finite partition at a smaller modulus obstructs
every phase-blind zero-free criterion on every incompatibility refinement. -/
theorem no_phaseBlind_of_negative_partition {G H : SimpleGraph P} (hGH : G ≤ H)
    {p q : ℤ} (hp : 0 ≤ p) (hq : 0 < q) (r : P → ℝ)
    (hr : ∀ x, (p : ℝ)/(q : ℝ) ≤ r x) (Λ : Finset P)
    (hsign : integerPartition G Λ p q < 0) :
    ¬ RealPhaseBlindZeroFree H r := by
  intro h
  have hpos : ∀ A : Finset P, 0 < negPartition H (fun _ => (p : ℝ)/(q : ℝ)) A :=
    fun A => negPartition_pos_of_phaseBlind H (fun _ => by positivity) hr h A
  have hposG := negPartition_pos_of_graph_le hGH (fun _ => (p : ℝ)/(q : ℝ))
    (fun _ => by positivity) hpos Λ
  have hneg := polymerPartition_neg_of_integerPartition_neg G Λ p q hq hsign
  have hh : negPartition G (fun _ => (p : ℝ)/(q : ℝ)) Λ =
      polymerPartition G Λ (fun _ => -(p : ℝ)/(q : ℝ)) := by
    simp [negPartition, neg_div]
  linarith

/-- The link-sharing certificate reduction at the requested coupling,
with the numerical sign discharged separately by the exact verifier. -/
theorem link_obstruction_of_certificate {β : ℝ} (hβ : (1761/1000 : ℝ) ≤ β)
    {H : SimpleGraph (OpenCube linkBox)} (href : cubeGraph linkBox 1 ≤ H)
    (hsign : linkCubeNumerator < 0) :
    ¬ RealPhaseBlindZeroFree H (fun _ => cubeCharacterActivity β) := by
  apply no_phaseBlind_of_negative_partition href (p := 73) (q := 5000)
    (by norm_num) (by norm_num) (fun _ => cubeCharacterActivity β) _ univ hsign
  intro _
  norm_num; exact (linkThreshold_lt_cubeActivity hβ).le

/-- The plaquette-sharing certificate reduction, including every
incompatibility refinement of the actual open-box graph. -/
theorem plaquette_obstruction_of_certificate {β : ℝ} (hβ : (2279/1000 : ℝ) ≤ β)
    {H : SimpleGraph (OpenCube plaquetteBox)} (href : cubeGraph plaquetteBox 2 ≤ H)
    (hsign : plaquetteCubeNumerator < 0) :
    ¬ RealPhaseBlindZeroFree H (fun _ => cubeCharacterActivity β) := by
  apply no_phaseBlind_of_negative_partition href (p := 117) (q := 2500)
    (by norm_num) (by norm_num) (fun _ => cubeCharacterActivity β) _ univ hsign
  intro _
  norm_num; exact (plaquetteThreshold_lt_cubeActivity hβ).le

/-- The full complex phase-blind consequence of the link certificate. -/
theorem link_complex_obstruction_of_certificate {β : ℝ} (hβ : (1761/1000 : ℝ) ≤ β)
    {H : SimpleGraph (OpenCube linkBox)} (href : cubeGraph linkBox 1 ≤ H)
    (hsign : linkCubeNumerator < 0) :
    ¬ PhaseBlindZeroFree H (fun _ => cubeCharacterActivity β) :=
  fun h => link_obstruction_of_certificate hβ href hsign (h.real H)

/-- The full complex phase-blind consequence of the plaquette certificate. -/
theorem plaquette_complex_obstruction_of_certificate {β : ℝ} (hβ : (2279/1000 : ℝ) ≤ β)
    {H : SimpleGraph (OpenCube plaquetteBox)} (href : cubeGraph plaquetteBox 2 ≤ H)
    (hsign : plaquetteCubeNumerator < 0) :
    ¬ PhaseBlindZeroFree H (fun _ => cubeCharacterActivity β) :=
  fun h => plaquette_obstruction_of_certificate hβ href hsign (h.real H)

/-- Ambient-system consequence: the actual link-sharing cube family
may be embedded into a larger incompatible-polymer family, with
additional incompatibilities allowed and the other activities arbitrary. -/
theorem link_ambient_obstruction_of_certificate {β : ℝ} (hβ : (1761/1000 : ℝ) ≤ β)
    (G : SimpleGraph P) (e : OpenCube linkBox ↪ P)
    (href : cubeGraph linkBox 1 ≤ G.comap e) (r : P → ℝ)
    (hr : ∀ x, 0 ≤ r x) (he : ∀ x, cubeCharacterActivity β ≤ r (e x))
    (hsign : linkCubeNumerator < 0) :
    ¬ PhaseBlindZeroFree G r := by
  intro h
  exact link_complex_obstruction_of_certificate hβ href hsign
    ((h.comap G hr e).mono he)

/-- Ambient-system consequence for the full 2^4 plaquette-sharing family. -/
theorem plaquette_ambient_obstruction_of_certificate {β : ℝ} (hβ : (2279/1000 : ℝ) ≤ β)
    (G : SimpleGraph P) (e : OpenCube plaquetteBox ↪ P)
    (href : cubeGraph plaquetteBox 2 ≤ G.comap e) (r : P → ℝ)
    (hr : ∀ x, 0 ≤ r x) (he : ∀ x, cubeCharacterActivity β ≤ r (e x))
    (hsign : plaquetteCubeNumerator < 0) :
    ¬ PhaseBlindZeroFree G r := by
  intro h
  exact plaquette_complex_obstruction_of_certificate hβ href hsign
    ((h.comap G hr e).mono he)

end TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes
