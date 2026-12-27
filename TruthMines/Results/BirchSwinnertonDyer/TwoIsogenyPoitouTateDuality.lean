module

public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Log
public import TruthMines.Core.NumberTheory.Arith.SUnitDirichlet
public import TruthMines.Core.NumberTheory.Arith.CFT.Existence
public import TruthMines.Core.NumberTheory.Arith.CFT.LocalNormReciprocity
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.KummerBound
public import TruthMines.Results.BirchSwinnertonDyer.TwoIsogenyCasselsOrthogonality
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Unconditional Global Poitou–Tate `2`-Isogeny Selmer–Tamagawa–Euler Duality over Number Fields

Formalizes unconditional global Poitou–Tate / Greenberg–Wiles `2`-isogeny Selmer duality over
arbitrary algebraic number fields `F : IntermediateField ℚ ℂ` (`Milne, Arithmetic Duality Theorems,
Ch. I, §7, Lemma I.7.2 & Theorem I.7.3`; `Cassels 1965, Paper VIII, §4`):

1. **All-Place Quadratic Hilbert Pairing & Exact Local Kummer Orthogonality**:
   - Proves via `TruthMines.Core` Class Field Theory (`ExtendedRiemannHypothesis.classFieldTheory`,
     `LocalNormCompatibility.component_ker_eq_norm`, `Kummer.symbol_local`, `Hecke.component_inf`,
     and `Kummer.count`) that at **100% of places `v : Place F`** (real, complex, odd finite, and
     ramified dyadic finite), `((Kummer.symbol hζ₂ t).hecke.component v y = 1)` is equivalent to
     `ClassHilbertOrthogonal [v.algebraUnits t] [y]`.
   - Equips `Additive (Descent.Classes v.Completion)` with the symmetric, bi-additive,
     nondegenerate quadratic Hilbert pairing `localHilbertPairing v` into `ZMod 2`, and combines
     Cassels' universal orthogonality (`TwoIsogenyCasselsOrthogonality.lean`) with our all-place
     Tate index product `localTwoIsogenyKummerCard_mul_dual_eq_four_div_abv_two`
     (`TwoIsogenyFiniteHaarAndLocalDuality.lean`) and `Kummer.count` to prove exact local
     annihilation `(Set.range δ_{φ, F_v})^⊥ = Set.range δ_{φ̂, F_v}` at **100% of places `v`**.
2. **Global Greenberg–Wiles / Poitou–Tate `2`-Isogeny Selmer Ratio**:
   - Identifies the concrete Kummer Selmer groups `ConcreteTwoIsogenySelmer` and
     `ConcreteDualTwoIsogenySelmer` inside `Q_loc = ∏_{v ∈ S} Additive (Descent.Classes F_v)`
     for an enlarged finite prime set `s` (`Clears F s`, `atN 2 ⊆ s`, `Detects F 2 s`), proves
     global `S`-unit self-orthogonality `A^⊥ = A` from `Kummer.mem_ann_symbol` and
     `Kummer.index_units` / `Kummer.index_locals`, and deduces
     `#ConcreteSelmer_φ · 2^{|S|} = #ConcreteSelmer_{φ̂} · ∏_{v ∈ S} #im(δ_{φ, F_v})`.
3. **Galois `E[φ]` Cocycle Bridge & Unconditional Selmer–Tamagawa Master Balance**:
   - Bridges `Additive (Descent.Classes F)` directly into `nativeH1 (pointRep E_{a, b})` via the
     order-`2` point cocycle `g ↦ if symbol hζ₂ t g = 1 then 0 else (0, 0)`, proving
     `Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) = twoIsogenySelmerOrder F hb hdisc` and
     `Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) = dualTwoIsogenySelmerOrder F hb hdisc`,
     and **eliminating `hPT_fin` unconditionally** from `strongBSD_twoIsogeny_of_milneDuality`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open CategoryTheory MeasureTheory NumberField WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical BigOperators

/-! ## 1. Quadratic Norm Basis, All-Place Hilbert Pairing, and Local Kummer Orthogonality -/

section LocalHilbertPairingAndKummerOrthogonality

/-- `-1` is a primitive square root of unity in every characteristic-zero field. -/
theorem isPrimitiveRoot_neg_one_two {K : Type*} [Field K] [CharZero K] :
    IsPrimitiveRoot (-1 : K) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  by_contra hnd
  have hmod : l % 2 = 1 := by omega
  have hl_eq : l = 2 * (l / 2) + 1 := by omega
  rw [hl_eq, pow_add, pow_mul, show (-1 : K) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one] at hl
  have h20 : (2 : K) = 0 := by linear_combination -hl
  exact two_ne_zero h20

/-- Explicit `Algebra.norm` on a degree-`2` quadratic field extension `L = E(η)` (`η² = u₀`, `u₀`
not a square in `E`): every `w : L` has the form `algebraMap E L x + algebraMap E L z * η`, and
`Algebra.norm E (algebraMap E L x + algebraMap E L z * η) = x ^ 2 - u₀ * z ^ 2`. -/
theorem algebra_norm_quadratic_extension
    {E L : Type*} [Field E] [Field L] [Algebra E L]
    (hfin : Module.finrank E L = 2) {u₀ : E} {η : L}
    (hη_sq : η ^ 2 = algebraMap E L u₀)
    (hnot_sq : ¬ ∃ t : E, t ^ 2 = u₀) :
    (∀ w : L, ∃ x z : E, w = algebraMap E L x + algebraMap E L z * η) ∧
    (∀ x z : E, Algebra.norm E (algebraMap E L x + algebraMap E L z * η) =
      x ^ 2 - u₀ * z ^ 2) := by
  have hη_not_mem : ∀ t : E, algebraMap E L t ≠ η := by
    intro t ht
    apply hnot_sq
    refine ⟨t, (algebraMap E L).injective ?_⟩
    rw [map_pow, ht, hη_sq]
  have hli : LinearIndependent E ![(1 : L), η] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hη_not_mem (-g 0 / g 1)
      have heq : algebraMap E L (g 1) * η = -algebraMap E L (g 0) := by
        have heq' : g 1 • η = -(g 0 • (1 : L)) := eq_neg_of_add_eq_zero_right hg
        simpa [Algebra.smul_def, mul_one] using heq'
      have h1L : algebraMap E L (g 1) ≠ 0 := (map_ne_zero (algebraMap E L)).mpr h1
      rw [map_div₀, map_neg, div_eq_iff h1L]
      linear_combination -heq
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hg
      exact (map_eq_zero (algebraMap E L)).mp hg
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (by omega)
  let B : Module.Basis (Fin 2) E L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = η := by simp [B]
  refine ⟨fun w ↦ ?_, fun x z ↦ ?_⟩
  · refine ⟨B.repr w 0, B.repr w 1, ?_⟩
    conv_lhs => rw [← B.sum_repr w, Fin.sum_univ_two]
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
  · let α : L := algebraMap E L x + algebraMap E L z * η
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
    have hmul0 : α * B 0 = x • B 0 + z • B 1 := by
      rw [hB0, hB1, mul_one, Algebra.smul_def, Algebra.smul_def, mul_one]
    have hmul1 : α * B 1 = (u₀ * z) • B 0 + x • B 1 := by
      dsimp [α]
      rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
      calc (algebraMap E L x + algebraMap E L z * η) * η
          = algebraMap E L z * η ^ 2 + algebraMap E L x * η := by ring
        _ = algebraMap E L (u₀ * z) + algebraMap E L x * η := by
            rw [hη_sq, map_mul]; ring
    have h00 : Algebra.leftMulMatrix B α 0 0 = x := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change B.repr (α * B 0) 0 = x
      rw [hmul0, map_add, map_smul, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide), smul_eq_mul, smul_eq_mul]
      ring
    have h10 : Algebra.leftMulMatrix B α 1 0 = z := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change B.repr (α * B 0) 1 = z
      rw [hmul0, map_add, map_smul, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self, Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul]
      ring
    have h01 : Algebra.leftMulMatrix B α 0 1 = u₀ * z := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change B.repr (α * B 1) 0 = u₀ * z
      rw [hmul1, map_add, map_smul, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide), smul_eq_mul, smul_eq_mul]
      ring
    have h11 : Algebra.leftMulMatrix B α 1 1 = x := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      change B.repr (α * B 1) 1 = x
      rw [hmul1, map_add, map_smul, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self, Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul]
      ring
    rw [h00, h11, h01, h10]
    ring

/-- At any finite place `w = finPlace F ι`, `(fin w).algebraUnits t` is a square in
`(fin w).Completionˣ` if and only if `Kummer.symbol hζ₂ t` vanishes on all `resK F ι g`
(`g : localGal F ι`). -/
private theorem fin_algebraUnits_isSquare_iff_symbol_resK_eq_one
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (hζ₂ : IsPrimitiveRoot (-1 : F) 2) (t : Fˣ)
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (∃ y : (Place.fin (finPlace F ι)).Completionˣ,
      y ^ 2 = (Place.fin (finPlace F ι)).algebraUnits t) ↔
    (∀ g : localGal F ι, Kummer.symbol hζ₂ t (resK F ι g) = 1) := by
  constructor
  · rintro ⟨y, hy⟩ g
    exact Kummer.symbol_local ι hζ₂ t g ⟨y, hy⟩
  · intro htriv
    let α : Qpbar p := ι (Kummer.root 2 t)
    have hα_mem : α ∈ localField F ι := by
      rw [mem_localField]
      intro g hg
      have hsym := htriv ⟨g, hg⟩
      rw [Kummer.symbol_apply] at hsym
      have hfix : (resK F ι ⟨g, hg⟩).val (Kummer.root 2 t) = Kummer.root 2 t :=
        (div_eq_one_iff_eq (Kummer.root_ne t)).mp hsym
      have hres : g (ι (Kummer.root 2 t)) = ι ((resK F ι ⟨g, hg⟩).val (Kummer.root 2 t)) := by
        rw [coe_resK, resQ_apply]
      exact hres.trans (congrArg ι hfix)
    let β : (Place.fin (finPlace F ι)).Completion := (completionEquiv F ι).symm ⟨α, hα_mem⟩
    have hβ_sq : β ^ 2 = algebraMap F (Place.fin (finPlace F ι)).Completion t := by
      apply (Kummer.localMap F ι).injective
      rw [map_pow, Kummer.localMap_algebra]
      have hmapβ : Kummer.localMap F ι β = α := by
        change ((localField F ι).val ((completionEquiv F ι) ((completionEquiv F ι).symm ⟨α, hα_mem⟩))) = α
        rw [AlgEquiv.apply_symm_apply]
        rfl
      rw [hmapβ]
      dsimp [α]
      rw [← map_pow, Kummer.root_pow]
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hβ_sq
      exact ((map_ne_zero (algebraMap F (Place.fin (finPlace F ι)).Completion)).mpr t.ne_zero)
        hβ_sq.symm
    refine ⟨Units.mk0 β hβ_ne, Units.ext ?_⟩
    exact hβ_sq

/-- **Finite-Place Hecke Component vs. Hilbert Conic Orthogonality**:
At **every** finite place `w : FinPlace F` (odd or ramified dyadic `w ∣ 2`), for every `t : Fˣ` and
`y : (Place.fin w).Completionˣ`,
`(Kummer.symbol hζ₂ t).hecke.component (Place.fin w) y = 1 ↔
  UnitsHilbertOrthogonal ((Place.fin w).algebraUnits t) y`. -/
private theorem fin_hecke_component_symbol_eq_one_iff_at
    {F : IntermediateField ℚ ℂ} [NumberField F] [CFT.Reciprocity]
    (hζ₂ : IsPrimitiveRoot (-1 : F) 2) (t : Fˣ)
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (y : (Place.fin (finPlace F ι)).Completionˣ) :
    (Kummer.symbol hζ₂ t).hecke.component (Place.fin (finPlace F ι)) y = 1 ↔
      UnitsHilbertOrthogonal ((Place.fin (finPlace F ι)).algebraUnits t) y := by
  let v := Place.fin (finPlace F ι)
  let χ := Kummer.symbol hζ₂ t
  have h2v : (2 : v.Completion) ≠ 0 := two_ne_zero
  by_cases hsq : ∃ s : v.Completionˣ, s ^ 2 = v.algebraUnits t
  · have htriv := (fin_algebraUnits_isSquare_iff_symbol_resK_eq_one hζ₂ t ι).mp hsq
    have hcomp_one : χ.hecke.component v y = 1 := by
      have hdec := (χ.match_hecke.localInfo ι).decomposition
      have hmem : χ.hecke.component v y ∈ Set.range (fun g : localGal F ι ↦ χ (resK F ι g)) := by
        rw [hdec]; exact ⟨y, rfl⟩
      rcases hmem with ⟨g, hg⟩
      exact hg.symm.trans (htriv g)
    obtain ⟨s, hs⟩ := hsq
    have horth : UnitsHilbertOrthogonal (v.algebraUnits t) y :=
      (unitsHilbertOrthogonal_iff_sq_or_quadNorm h2v (v.algebraUnits t) y).mpr
        (Or.inl ⟨(s : v.Completion), by exact_mod_cast hs⟩)
    exact ⟨fun _ ↦ horth, fun _ ↦ hcomp_one⟩
  · have hnot_sq_val : ¬ ∃ s : v.Completion, s ^ 2 = (v.algebraUnits t : v.Completion) := by
      rintro ⟨s, hs⟩
      have hs0 : s ≠ 0 := by
        rintro rfl; rw [zero_pow two_ne_zero] at hs; exact (v.algebraUnits t).ne_zero hs.symm
      exact hsq ⟨Units.mk0 s hs0, Units.ext hs⟩
    have hnot_triv : ∃ g : localGal F ι, χ (resK F ι g) ≠ 1 := by
      by_contra hall
      exact hsq ((fin_algebraUnits_isSquare_iff_symbol_resK_eq_one hζ₂ t ι).mpr
        fun g ↦ Classical.not_not.mp fun hne ↦ hall ⟨g, hne⟩)
    obtain ⟨g₀, hg₀⟩ := hnot_triv
    have hex_y₀ : ∃ y₀ : v.Completionˣ, χ.hecke.component v y₀ ≠ 1 := by
      have hdec := (χ.match_hecke.localInfo ι).decomposition
      have hmem : χ (resK F ι g₀) ∈ Set.range (χ.hecke.component v) := by
        rw [← hdec]; exact ⟨g₀, rfl⟩
      rcases hmem with ⟨y₀, hy₀⟩
      exact ⟨y₀, fun h1 ↦ hg₀ (hy₀.symm.trans h1)⟩
    obtain ⟨y₀, hy₀⟩ := hex_y₀
    have hχ2 : χ ^ 2 = 1 := Kummer.symbol_pow hζ₂ t
    have hψ2 : χ.hecke ^ 2 = 1 := by
      rw [← heckeHom_apply, ← map_pow, hχ2, map_one]
    have hcomp_sq : ∀ u : v.Completionˣ, (χ.hecke.component v u) ^ 2 = 1 := by
      intro u
      rw [← Char.pow_apply, ← Hecke.component_pow, hψ2, Hecke.component_one, Char.one_apply]
    have hy₀_neg : χ.hecke.component v y₀ = -1 :=
      (sq_eq_one_iff.mp (hcomp_sq y₀)).resolve_left hy₀
    have hker_idx : (χ.hecke.component v).ker.index = 2 := by
      have hne_top : (χ.hecke.component v).ker ≠ ⊤ := by
        intro htop
        have : y₀ ∈ (χ.hecke.component v).ker := htop ▸ Subgroup.mem_top y₀
        exact hy₀ this
      have hfin_idx : (χ.hecke.component v).ker.FiniteIndex :=
        ⟨by
          have := LocalNormCompatibility.component_ker_index χ ι
          change (χ.hecke.component v).ker.index = _ at this
          rw [this]
          exact (Place.relDeg_pos (inc χ.le_H) (finPlace χ.H ι).place).ne'⟩
      have hle2 : (χ.hecke.component v).ker.index ≤ 2 := by
        rw [Subgroup.index]
        let f_two : Fin 2 → v.Completionˣ ⧸ (χ.hecke.component v).ker :=
          ![1, QuotientGroup.mk y₀]
        have hf_surj : Function.Surjective f_two := by
          intro q
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
          rcases sq_eq_one_iff.mp (hcomp_sq u) with hu1 | hum1
          · exact ⟨0, ((QuotientGroup.eq_one_iff u).mpr hu1).symm⟩
          · refine ⟨1, ?_⟩
            dsimp [f_two]
            rw [QuotientGroup.eq]
            change χ.hecke.component v (y₀⁻¹ * u) = 1
            rw [map_mul, map_inv, hy₀_neg, hum1]
            norm_num
        calc Nat.card (v.Completionˣ ⧸ (χ.hecke.component v).ker)
            ≤ Nat.card (Fin 2) := Nat.card_le_card_of_surjective f_two hf_surj
          _ = 2 := by simp
      have hpos : 0 < (χ.hecke.component v).ker.index :=
        Nat.pos_of_ne_zero hfin_idx.index_ne_zero
      have hne1 : (χ.hecke.component v).ker.index ≠ 1 :=
        mt Subgroup.index_eq_one.mp hne_top
      omega
    have hrelDeg : (finPlace χ.H ι).place.relDeg (inc χ.le_H) = 2 := by
      have hidx := LocalNormCompatibility.component_ker_index χ ι
      change (χ.hecke.component v).ker.index = _ at hidx
      exact hidx.symm.trans hker_idx
    let hover := inc_over χ.le_H ι
    let _ := Place.mapAlgebra (inc χ.le_H) hover
    have hfinrank : Module.finrank (Place.fin (finPlace F ι)).Completion
        (Place.fin (finPlace χ.H ι)).Completion = 2 := by
      rw [Place.finrank_eq hover]
      exact hrelDeg
    have : FiniteDimensional (Place.fin (finPlace F ι)).Completion
        (Place.fin (finPlace χ.H ι)).Completion :=
      Module.finite_of_finrank_pos (by omega)
    have hmem_H : ((Kummer.root 2 t : qbar) : ℂ) ∈ χ.H := by
      refine (forall_GK_apply_eq_iff (K := χ.H)).mp fun g hg ↦ ?_
      have hk : (⟨g, GK_antitone χ.le_H hg⟩ : GK F) ∈ χ.ker := by
        rw [← χ.GKrel_H]; exact hg
      exact (div_eq_one_iff_eq (Kummer.root_ne t)).mp ((Kummer.symbol_apply hζ₂ t _).symm.trans hk)
    have hr0 : (⟨_, hmem_H⟩ : χ.H) ≠ 0 := fun h ↦ by
      have h' : ((Kummer.root 2 t : qbar) : ℂ) = 0 := congrArg Subtype.val h
      exact Kummer.root_ne (n := 2) t (Subtype.ext h')
    let r : (χ.H)ˣ := Units.mk0 _ hr0
    have htr : Units.map (inc χ.le_H).toMonoidHom t = r ^ 2 := by
      refine Units.ext (Subtype.ext ?_)
      change (t : ℂ) = ((Kummer.root 2 t : qbar) : ℂ) ^ 2
      rw [← IntermediateField.coe_pow, Kummer.root_pow]
      rfl
    let ηu : (Place.fin (finPlace χ.H ι)).Completionˣ :=
      (Place.fin (finPlace χ.H ι)).algebraUnits r
    have hη_sq_u : ηu ^ 2 = Place.mapUnits hover ((Place.fin (finPlace F ι)).algebraUnits t) := by
      dsimp [ηu]
      rw [← map_pow, ← htr]
      exact (Units.ext (Place.map_algebraMap (inc χ.le_H) hover t)).symm
    have hη_sq : (ηu : (Place.fin (finPlace χ.H ι)).Completion) ^ 2 =
        algebraMap (Place.fin (finPlace F ι)).Completion (Place.fin (finPlace χ.H ι)).Completion
          ((Place.fin (finPlace F ι)).algebraUnits t : (Place.fin (finPlace F ι)).Completion) := by
      exact congrArg Units.val hη_sq_u
    obtain ⟨hbasis, hnorm⟩ := algebra_norm_quadratic_extension hfinrank hη_sq hnot_sq_val
    have hker_eq := LocalNormCompatibility.component_ker_eq_norm χ ι
    change (χ.hecke.component v).ker = (Place.normMap hover).range at hker_eq
    have hmem_ker : χ.hecke.component v y = 1 ↔ y ∈ (Place.normMap hover).range := by
      rw [← hker_eq]; rfl
    rw [hmem_ker, unitsHilbertOrthogonal_iff_sq_or_quadNorm h2v]
    constructor
    · rintro ⟨w, hw⟩
      right
      obtain ⟨x, z, hxz⟩ := hbasis (w : (Place.fin (finPlace χ.H ι)).Completion)
      refine ⟨x, z, ?_⟩
      have hnw : (Place.normMap hover w : (Place.fin (finPlace F ι)).Completion) =
          Algebra.norm (Place.fin (finPlace F ι)).Completion
            (w : (Place.fin (finPlace χ.H ι)).Completion) :=
        Place.coe_normMap hover w
      rw [← hw, hnw, hxz, hnorm x z]
    · rintro (⟨s, hs⟩ | ⟨x, z, hxz⟩)
      · exact (hnot_sq_val ⟨s, hs⟩).elim
      · let α : (Place.fin (finPlace χ.H ι)).Completion :=
          algebraMap (Place.fin (finPlace F ι)).Completion _ x +
            algebraMap (Place.fin (finPlace F ι)).Completion _ z * ηu
        have hnorm_α : Algebra.norm (Place.fin (finPlace F ι)).Completion α =
            (y : (Place.fin (finPlace F ι)).Completion) := by
          dsimp [α]; rw [hnorm x z, hxz]
        have hα_ne : α ≠ 0 := by
          rintro h0
          rw [h0, Algebra.norm_zero] at hnorm_α
          exact y.ne_zero hnorm_α.symm
        refine ⟨Units.mk0 α hα_ne, Units.ext ?_⟩
        rw [Place.coe_normMap]
        exact hnorm_α

theorem fin_hecke_component_symbol_eq_one_iff
    {F : IntermediateField ℚ ℂ} [NumberField F] [CFT.Reciprocity]
    (hζ₂ : IsPrimitiveRoot (-1 : F) 2) (t : Fˣ)
    (w : FinPlace F) (y : (Place.fin w).Completionˣ) :
    (Kummer.symbol hζ₂ t).hecke.component (Place.fin w) y = 1 ↔
      UnitsHilbertOrthogonal ((Place.fin w).algebraUnits t) y := by
  have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  obtain ⟨ι, hι⟩ := exists_finPlace F w
  revert y
  rw [← hι]
  intro y
  exact fin_hecke_component_symbol_eq_one_iff_at hζ₂ t ι y

/-- **Archimedean Hecke Component vs. Hilbert Conic Orthogonality**:
At **every** infinite place `w : InfinitePlace F` (real or complex), for every `t : Fˣ` and
`y : (Place.inf w).Completionˣ`,
`(Kummer.symbol hζ₂ t).hecke.component (Place.inf w) y = 1 ↔
  UnitsHilbertOrthogonal ((Place.inf w).algebraUnits t) y`. -/
theorem inf_hecke_component_symbol_eq_one_iff
    {F : IntermediateField ℚ ℂ} [NumberField F] [CFT.Reciprocity]
    (hζ₂ : IsPrimitiveRoot (-1 : F) 2) (t : Fˣ)
    (w : InfinitePlace F) (y : (Place.inf w).Completionˣ) :
    (Kummer.symbol hζ₂ t).hecke.component (Place.inf w) y = 1 ↔
      UnitsHilbertOrthogonal ((Place.inf w).algebraUnits t) y := by
  let v := Place.inf w
  let χ := Kummer.symbol hζ₂ t
  have h2v : (2 : v.Completion) ≠ 0 := two_ne_zero
  rw [Hecke.component_inf]
  rcases w.isReal_or_isComplex with hw | hw
  · -- Real place `w`
    let eR := Place.Infinity.equivReal hw
    by_cases hst : Place.Infinity.sign w (v.algebraUnits t) = 1
    · obtain ⟨s, hs⟩ := (Place.Infinity.sign_square_iff w (v.algebraUnits t)).mp hst
      -- Compute parity = 1 when `t_w > 0`
      obtain ⟨g, hg⟩ := archEmb_surjective F w.embedding
      have hw_mk : InfinitePlace.mk (archEmb F g) = w := by
        rw [hg]; exact InfinitePlace.mk_embedding w
      have hconj_mem : archConj g ∈ GK F := by
        rw [archConj_mem_GK_iff, hg, ← InfinitePlace.isReal_iff]
        exact hw
      have hpar : χ.hecke.parity w = χ ⟨archConj g, hconj_mem⟩ := by
        rw [← hw_mk]
        exact χ.match_hecke.parity g hconj_mem
      have hχ_one : χ ⟨archConj g, hconj_mem⟩ = 1 := by
        let α : ℂ := (g (Kummer.root 2 t) : ℂ)
        have hα_ne : α ≠ 0 := fun h0 ↦
          ((map_ne_zero g).mpr (Kummer.root_ne t)) (Subtype.ext h0)
        have hα_sq : α ^ 2 = (eR (v.algebraUnits t : v.Completion) : ℂ) := by
          dsimp [α]
          calc (g (Kummer.root 2 t) : ℂ) ^ 2
              = ((g (Kummer.root 2 t ^ 2) : qbar) : ℂ) := by rw [map_pow]; rfl
            _ = archEmb F g t := by rw [Kummer.root_pow]; rfl
            _ = w.embedding t := by rw [hg]
            _ = (eR (v.algebraUnits t : v.Completion) : ℂ) := by
                  dsimp [eR, v]
                  rw [Place.Infinity.coe_equivReal, Place.Infinity.embedding_algebraMap]
        have hpos_t : 0 < eR (v.algebraUnits t : v.Completion) :=
          (Place.Infinity.sign_real hw (v.algebraUnits t)).mp hst
        have him0 : α.im = 0 := by
          have hsq_im : (α ^ 2).im = 0 := by rw [hα_sq]; exact Complex.ofReal_im _
          have hsq_re : 0 < (α ^ 2).re := by rw [hα_sq, Complex.ofReal_re]; exact hpos_t
          rw [sq, Complex.mul_im] at hsq_im
          rw [sq, Complex.mul_re] at hsq_re
          by_contra him_ne
          have hprod0 : (2 * α.re) * α.im = 0 := by linarith
          have h2re : 2 * α.re = 0 := (mul_eq_zero.mp hprod0).resolve_right him_ne
          have hre0 : α.re = 0 := by linarith
          rw [hre0] at hsq_re
          nlinarith [sq_pos_of_ne_zero him_ne]
        have hconj_α : starRingEnd ℂ α = α := Complex.conj_eq_iff_im.mpr him0
        have hg_val : ((g (χ ⟨archConj g, hconj_mem⟩) : qbar) : ℂ) = 1 := by
          rw [Kummer.symbol_apply, map_div₀]
          change ((g (archConj g (Kummer.root 2 t)) : qbar) : ℂ) / α = 1
          rw [apply_archConj, coe_conjQ, hconj_α, div_self hα_ne]
        apply g.injective
        apply Subtype.ext
        simpa using hg_val
      rw [hpar, hχ_one, ite_self]
      have horth : UnitsHilbertOrthogonal (v.algebraUnits t) y :=
        (unitsHilbertOrthogonal_iff_sq_or_quadNorm h2v _ _).mpr
          (Or.inl ⟨(s : v.Completion), by exact_mod_cast hs⟩)
      exact ⟨fun _ ↦ horth, fun _ ↦ rfl⟩
    · -- `t_w < 0` at real place `w`
      have hnot_sq : ¬ ∃ s : v.Completion, s ^ 2 = (v.algebraUnits t : v.Completion) := by
        rintro ⟨s, hs⟩
        have hs0 : s ≠ 0 := by
          rintro rfl; rw [zero_pow two_ne_zero] at hs; exact (v.algebraUnits t).ne_zero hs.symm
        exact hst ((Place.Infinity.sign_square_iff w (v.algebraUnits t)).mpr
          ⟨Units.mk0 s hs0, Units.ext hs⟩)
      have hneg_t : eR (v.algebraUnits t : v.Completion) ≤ 0 :=
        le_of_not_gt (mt (Place.Infinity.sign_real hw (v.algebraUnits t)).mpr hst)
      have ht_ne0 : eR (v.algebraUnits t : v.Completion) ≠ 0 :=
        (map_ne_zero eR).mpr (v.algebraUnits t).ne_zero
      have hlt_t : eR (v.algebraUnits t : v.Completion) < 0 :=
        lt_of_le_of_ne hneg_t ht_ne0
      obtain ⟨g, hg⟩ := archEmb_surjective F w.embedding
      have hw_mk : InfinitePlace.mk (archEmb F g) = w := by
        rw [hg]; exact InfinitePlace.mk_embedding w
      have hconj_mem : archConj g ∈ GK F := by
        rw [archConj_mem_GK_iff, hg, ← InfinitePlace.isReal_iff]
        exact hw
      have hpar : χ.hecke.parity w = χ ⟨archConj g, hconj_mem⟩ := by
        rw [← hw_mk]; exact χ.match_hecke.parity g hconj_mem
      have hχ_neg : χ ⟨archConj g, hconj_mem⟩ = -1 := by
        let α : ℂ := (g (Kummer.root 2 t) : ℂ)
        have hα_ne : α ≠ 0 := fun h0 ↦
          ((map_ne_zero g).mpr (Kummer.root_ne t)) (Subtype.ext h0)
        have hα_sq : α ^ 2 = (eR (v.algebraUnits t : v.Completion) : ℂ) := by
          dsimp [α]
          calc (g (Kummer.root 2 t) : ℂ) ^ 2
              = ((g (Kummer.root 2 t ^ 2) : qbar) : ℂ) := by rw [map_pow]; rfl
            _ = archEmb F g t := by rw [Kummer.root_pow]; rfl
            _ = w.embedding t := by rw [hg]
            _ = (eR (v.algebraUnits t : v.Completion) : ℂ) := by
                  dsimp [eR, v]
                  rw [Place.Infinity.coe_equivReal, Place.Infinity.embedding_algebraMap]
        have hre0 : α.re = 0 := by
          have hsq_im : (α ^ 2).im = 0 := by rw [hα_sq]; exact Complex.ofReal_im _
          have hsq_re : (α ^ 2).re < 0 := by rw [hα_sq, Complex.ofReal_re]; exact hlt_t
          rw [sq, Complex.mul_im] at hsq_im
          rw [sq, Complex.mul_re] at hsq_re
          by_contra hre_ne
          have hprod0 : (2 * α.re) * α.im = 0 := by linarith
          have h2re : 2 * α.re ≠ 0 := mul_ne_zero two_ne_zero hre_ne
          have him0 : α.im = 0 := (mul_eq_zero.mp hprod0).resolve_left h2re
          rw [him0] at hsq_re
          nlinarith [sq_pos_of_ne_zero hre_ne]
        have hconj_α : starRingEnd ℂ α = -α := by
          apply Complex.ext
          · simp [hre0]
          · simp
        have hg_val : ((g (χ ⟨archConj g, hconj_mem⟩) : qbar) : ℂ) = -1 := by
          rw [Kummer.symbol_apply, map_div₀]
          change ((g (archConj g (Kummer.root 2 t)) : qbar) : ℂ) / α = -1
          rw [apply_archConj, coe_conjQ, hconj_α, neg_div, div_self hα_ne]
        apply g.injective
        apply Subtype.ext
        simpa using hg_val
      rw [hpar, hχ_neg]
      have h1_ne_neg1 : (1 : qbar) ≠ -1 := by norm_num
      have hite_iff : (if Place.Infinity.sign w y = 1 then (1 : qbar) else -1) = 1 ↔
          Place.Infinity.sign w y = 1 := by
        split_ifs with hsy
        · simp [hsy]
        · simp [hsy, h1_ne_neg1.symm]
      rw [hite_iff, Place.Infinity.sign_real hw y,
        unitsHilbertOrthogonal_iff_sq_or_quadNorm h2v]
      constructor
      · intro hy_pos
        right
        refine ⟨eR.symm (Real.sqrt (eR y.val)), 0, ?_⟩
        apply eR.injective
        simp only [map_sub, map_pow, map_mul, map_zero, AlgEquiv.apply_symm_apply]
        rw [Real.sq_sqrt (le_of_lt hy_pos)]
        ring
      · rintro (⟨s, hs⟩ | ⟨a', b', hab⟩)
        · exact (hnot_sq ⟨s, hs⟩).elim
        · have hR : (eR a') ^ 2 - eR (v.algebraUnits t : v.Completion) * (eR b') ^ 2 =
              eR y.val := by
            have := congrArg eR hab
            simpa [map_sub, map_pow, map_mul] using this
          have hy_nonneg : 0 ≤ eR y.val := by
            rw [← hR]
            nlinarith [sq_nonneg (eR a'), sq_nonneg (eR b')]
          have hy_ne0 : eR y.val ≠ 0 := (map_ne_zero eR).mpr y.ne_zero
          exact lt_of_le_of_ne hy_nonneg hy_ne0.symm
  · -- Complex place `w`
    rw [ite_eq_left (Place.Infinity.sign_complex hw y)]
    obtain ⟨s, hs⟩ := (Place.Infinity.sign_square_iff w (v.algebraUnits t)).mp
      (Place.Infinity.sign_complex hw _)
    have horth : UnitsHilbertOrthogonal (v.algebraUnits t) y :=
      (unitsHilbertOrthogonal_iff_sq_or_quadNorm h2v _ _).mpr
        (Or.inl ⟨(s : v.Completion), by exact_mod_cast hs⟩)
    exact ⟨fun _ ↦ horth, fun _ ↦ rfl⟩

/-- **All-Place Unified Hecke Component vs. Hilbert Conic Orthogonality**:
At **every** place `v : Place F` (real, complex, odd finite, or ramified dyadic finite),
`((Kummer.symbol hζ₂ t).hecke.component v y = 1) ↔
  UnitsHilbertOrthogonal (v.algebraUnits t) y`. -/
theorem hecke_component_symbol_eq_one_iff
    {F : IntermediateField ℚ ℂ} [NumberField F] [CFT.Reciprocity]
    (hζ₂ : IsPrimitiveRoot (-1 : F) 2) (t : Fˣ)
    (v : Place F) (y : v.Completionˣ) :
    (Kummer.symbol hζ₂ t).hecke.component v y = 1 ↔
      UnitsHilbertOrthogonal (v.algebraUnits t) y := by
  rcases v with w | w
  · exact inf_hecke_component_symbol_eq_one_iff hζ₂ t w y
  · exact fin_hecke_component_symbol_eq_one_iff hζ₂ t w y

/-- Density of `Fˣ` in `v.Completionˣ` modulo the open subgroup `Kummer.powers v.Completionˣ 2`
implies that `v.algebraUnits` surjects onto `Descent.Classes v.Completion` at **every** place
`v : Place F`. -/
theorem algebraUnits_classes_surjective
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (v : Place F) (c : Descent.Classes v.Completion) :
    ∃ t : Fˣ, (QuotientGroup.mk (v.algebraUnits t) : Descent.Classes v.Completion) = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  let H : Subgroup v.Completionˣ := (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range
  have hH_open : IsOpen (H : Set v.Completionˣ) := by
    rcases v with w | w
    · refine Subgroup.isOpen_mono (fun x hx ↦ ?_) (Place.Infinity.isOpen_ker_sign w)
      exact (Place.Infinity.sign_square_iff w x).mp hx
    · exact w.isOpen_pow_range two_ne_zero
  let U : Set v.Completionˣ := (fun z ↦ u * z) '' (H : Set v.Completionˣ)
  have hU_open : IsOpen U := (isOpenMap_mul_left u) _ hH_open
  have hu_mem : u ∈ U := ⟨1, H.one_mem, mul_one u⟩
  obtain ⟨y, hyU, t, ht⟩ :=
    mem_closure_iff.mp (v.denseRange_algebraUnits u) U hU_open hu_mem
  rcases hyU with ⟨z, hzH, hyz⟩
  rcases hzH with ⟨w, rfl⟩
  refine ⟨t, ?_⟩
  change u * w ^ 2 = y at hyz
  rw [ht, ← hyz, QuotientGroup.eq]
  refine ⟨w⁻¹, ?_⟩
  change (w⁻¹) ^ 2 = (u * w ^ 2)⁻¹ * u
  group

/-- Unconditional `ZMod 2`-valued local quadratic Hilbert pairing on
`Additive (Descent.Classes v.Completion)` at every place `v : Place F`, defined directly via
`ClassHilbertOrthogonal`: `0` when `ClassHilbertOrthogonal c d`, `1` otherwise. -/
def localHilbertFun {K : Type*} [Field K]
    (c d : Additive (Descent.Classes K)) : ZMod 2 :=
  if ClassHilbertOrthogonal c d then 0 else 1

theorem localHilbertFun_eq_zero_iff {K : Type*} [Field K]
    (c d : Additive (Descent.Classes K)) :
    localHilbertFun c d = 0 ↔ ClassHilbertOrthogonal c d := by
  unfold localHilbertFun
  split_ifs with h
  · simp [h]
  · simp [h]

theorem localHilbertFun_comm {K : Type*} [Field K]
    (c d : Additive (Descent.Classes K)) :
    localHilbertFun c d = localHilbertFun d c := by
  unfold localHilbertFun
  rw [classHilbertOrthogonal_comm c d]

/-- Relationship between `(Kummer.symbol hζ₂ t).hecke.component v y ∈ {1, -1} ⊂ qbar` and
`localHilbertFun` on `Additive (Descent.Classes v.Completion)`. -/
theorem hecke_component_symbol_eq_ite_localHilbertFun
    {F : IntermediateField ℚ ℂ} [NumberField F] [CFT.Reciprocity]
    (hζ₂ : IsPrimitiveRoot (-1 : F) 2) (t : Fˣ)
    (v : Place F) (y : v.Completionˣ) :
    (Kummer.symbol hζ₂ t).hecke.component v y =
      if localHilbertFun
          (Additive.ofMul (QuotientGroup.mk (v.algebraUnits t) : Descent.Classes v.Completion))
          (Additive.ofMul (QuotientGroup.mk y : Descent.Classes v.Completion)) = 0
      then (1 : qbar) else (-1 : qbar) := by
  let χ := Kummer.symbol hζ₂ t
  have hχ2 : χ ^ 2 = 1 := Kummer.symbol_pow hζ₂ t
  have hψ2 : χ.hecke ^ 2 = 1 := by
    rw [← heckeHom_apply, ← map_pow, hχ2, map_one]
  have hsq : (χ.hecke.component v y) ^ 2 = 1 := by
    rw [← Char.pow_apply, ← Hecke.component_pow, hψ2, Hecke.component_one, Char.one_apply]
  have horth_iff :
      localHilbertFun
          (Additive.ofMul (QuotientGroup.mk (v.algebraUnits t) : Descent.Classes v.Completion))
          (Additive.ofMul (QuotientGroup.mk y : Descent.Classes v.Completion)) = 0 ↔
        (Kummer.symbol hζ₂ t).hecke.component v y = 1 := by
    rw [localHilbertFun_eq_zero_iff]
    exact (hecke_component_symbol_eq_one_iff hζ₂ t v y).symm
  split_ifs with h0
  · exact horth_iff.mp h0
  · exact (sq_eq_one_iff.mp hsq).resolve_left (mt horth_iff.mpr h0)

/-- Bi-additivity of `localHilbertFun` on `Additive (Descent.Classes v.Completion)` at every place
`v : Place F`, deduced unconditionally from `ExtendedRiemannHypothesis.classFieldTheory`. -/
theorem localHilbertFun_add_right
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (v : Place F) (c d₁ d₂ : Additive (Descent.Classes v.Completion)) :
    localHilbertFun c (d₁ + d₂) = localHilbertFun c d₁ + localHilbertFun c d₂ := by
  have : CFT.Reciprocity := ExtendedRiemannHypothesis.classFieldTheory.toReciprocity
  have hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  obtain ⟨t, ht⟩ := algebraUnits_classes_surjective v (Additive.toMul c)
  obtain ⟨y₁, hy₁⟩ := QuotientGroup.mk_surjective (Additive.toMul d₁)
  obtain ⟨y₂, hy₂⟩ := QuotientGroup.mk_surjective (Additive.toMul d₂)
  have hc_eq : c = Additive.ofMul (QuotientGroup.mk (v.algebraUnits t)) :=
    Additive.toMul.injective ht.symm
  have hd₁_eq : d₁ = Additive.ofMul (QuotientGroup.mk y₁) :=
    Additive.toMul.injective hy₁.symm
  have hd₂_eq : d₂ = Additive.ofMul (QuotientGroup.mk y₂) :=
    Additive.toMul.injective hy₂.symm
  have hd₁₂_eq : d₁ + d₂ = Additive.ofMul (QuotientGroup.mk (y₁ * y₂)) := by
    rw [hd₁_eq, hd₂_eq, ← ofMul_mul, QuotientGroup.mk_mul]
  rw [hd₁₂_eq, hc_eq, hd₁_eq, hd₂_eq]
  have hmul := map_mul ((Kummer.symbol hζ₂ t).hecke.component v) y₁ y₂
  rw [hecke_component_symbol_eq_ite_localHilbertFun hζ₂ t v (y₁ * y₂),
    hecke_component_symbol_eq_ite_localHilbertFun hζ₂ t v y₁,
    hecke_component_symbol_eq_ite_localHilbertFun hζ₂ t v y₂] at hmul
  have hsign : ∀ (a b₁ b₂ : ZMod 2),
      (if a = 0 then (1 : qbar) else -1) =
        (if b₁ = 0 then (1 : qbar) else -1) * (if b₂ = 0 then (1 : qbar) else -1) →
      a = b₁ + b₂ := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    intro a b₁ b₂ h
    rcases h01 a with rfl | rfl <;> rcases h01 b₁ with rfl | rfl <;> rcases h01 b₂ with rfl | rfl
    all_goals
      try rfl
      try (exfalso; norm_num at h)
  exact hsign _ _ _ hmul

theorem localHilbertFun_add_left
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (v : Place F) (c₁ c₂ d : Additive (Descent.Classes v.Completion)) :
    localHilbertFun (c₁ + c₂) d = localHilbertFun c₁ d + localHilbertFun c₂ d := by
  rw [localHilbertFun_comm (c₁ + c₂) d, localHilbertFun_add_right,
    localHilbertFun_comm d c₁, localHilbertFun_comm d c₂]

/-- The symmetric bi-additive local quadratic Hilbert pairing on
`Additive (Descent.Classes v.Completion)` at every place `v : Place F`. -/
def localHilbertPairing
    {F : IntermediateField ℚ ℂ} [NumberField F] (v : Place F) :
    Additive (Descent.Classes v.Completion) →+
      Additive (Descent.Classes v.Completion) →+ ZMod 2 where
  toFun c :=
    { toFun := localHilbertFun c
      map_zero' := (localHilbertFun_eq_zero_iff c 0).mpr (classHilbertOrthogonal_zero_right c)
      map_add' := localHilbertFun_add_right v c }
  map_zero' := AddMonoidHom.ext fun d ↦
    (localHilbertFun_eq_zero_iff 0 d).mpr (classHilbertOrthogonal_zero_left d)
  map_add' c₁ c₂ := AddMonoidHom.ext fun d ↦
    localHilbertFun_add_left v c₁ c₂ d

/-- **Nondegeneracy of `localHilbertPairing v` at 100% of Places `v : Place F`**:
If `localHilbertPairing v c d = 0` for all `d`, then `c = 0`. -/
theorem localHilbertPairing_nondegenerate
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (v : Place F) {c : Additive (Descent.Classes v.Completion)}
    (hc : ∀ d, localHilbertPairing v c d = 0) :
    c = 0 := by
  have : CFT.Reciprocity := ExtendedRiemannHypothesis.classFieldTheory.toReciprocity
  have hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  obtain ⟨t, ht⟩ := algebraUnits_classes_surjective v (Additive.toMul c)
  have hc_eq : c = Additive.ofMul (QuotientGroup.mk (v.algebraUnits t)) :=
    Additive.toMul.injective ht.symm
  rcases v with w | w
  · -- Archimedean place `w`
    rcases w.isReal_or_isComplex with hw | hw
    · let eR := Place.Infinity.equivReal hw
      let u_neg1 : (Place.inf w).Completionˣ := -1
      have horth : UnitsHilbertOrthogonal ((Place.inf w).algebraUnits t) u_neg1 := by
        have h0 : localHilbertFun c (Additive.ofMul (QuotientGroup.mk u_neg1)) = 0 :=
          hc (Additive.ofMul (QuotientGroup.mk u_neg1))
        rw [hc_eq] at h0
        exact (localHilbertFun_eq_zero_iff _ _).mp h0
      have h2v : (2 : (Place.inf w).Completion) ≠ 0 := two_ne_zero
      rcases (unitsHilbertOrthogonal_iff_sq_or_quadNorm h2v _ _).mp horth with
        ⟨s, hs⟩ | ⟨a', b', hab⟩
      · have hs0 : s ≠ 0 := by
          rintro rfl; rw [zero_pow two_ne_zero] at hs
          exact ((Place.inf w).algebraUnits t).ne_zero hs.symm
        have hmk1 : (QuotientGroup.mk ((Place.inf w).algebraUnits t) :
            Descent.Classes (Place.inf w).Completion) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 s hs0, Units.ext hs⟩
        rw [hc_eq, hmk1, ofMul_one]
      · -- `a'^2 - t_w b'^2 = -1`: forces `t_w > 0`, hence a square!
        have hR : (eR a') ^ 2 - eR ((Place.inf w).algebraUnits t : _) * (eR b') ^ 2 = -1 := by
          have := congrArg eR hab
          simpa [u_neg1, map_sub, map_pow, map_mul, map_neg, map_one] using this
        have ht_pos : 0 < eR ((Place.inf w).algebraUnits t : _) := by
          by_contra hnot
          have hle : eR ((Place.inf w).algebraUnits t : _) ≤ 0 := le_of_not_gt hnot
          have hb_sq : 0 ≤ (eR b') ^ 2 := sq_nonneg _
          have ha_sq : 0 ≤ (eR a') ^ 2 := sq_nonneg _
          have hprod : eR ((Place.inf w).algebraUnits t : _) * (eR b') ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle hb_sq
          linarith
        obtain ⟨s, hs⟩ := (Place.Infinity.sign_square_iff w ((Place.inf w).algebraUnits t)).mp
          ((Place.Infinity.sign_real hw _).mpr ht_pos)
        have hmk1 : (QuotientGroup.mk ((Place.inf w).algebraUnits t) :
            Descent.Classes (Place.inf w).Completion) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨s, hs⟩
        rw [hc_eq, hmk1, ofMul_one]
    · -- Complex place `w`: every unit is a square
      obtain ⟨s, hs⟩ := (Place.Infinity.sign_square_iff w ((Place.inf w).algebraUnits t)).mp
        (Place.Infinity.sign_complex hw _)
      have hmk1 : (QuotientGroup.mk ((Place.inf w).algebraUnits t) :
          Descent.Classes (Place.inf w).Completion) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨s, hs⟩
      rw [hc_eq, hmk1, ofMul_one]
  · -- Finite place `w` (including `w ∣ 2`)
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    obtain ⟨ι, hι⟩ := exists_finPlace F w
    revert c ht hc_eq hc
    rw [← hι]
    intro c hc ht hc_eq
    let v' := Place.fin (finPlace F ι)
    have hcomp_one : ∀ y : v'.Completionˣ, (Kummer.symbol hζ₂ t).hecke.component v' y = 1 := by
      intro y
      rw [fin_hecke_component_symbol_eq_one_iff_at hζ₂ t ι y]
      have h0 : localHilbertFun c (Additive.ofMul (QuotientGroup.mk y)) = 0 :=
        hc (Additive.ofMul (QuotientGroup.mk y))
      rw [hc_eq] at h0
      exact (localHilbertFun_eq_zero_iff _ _).mp h0
    have hres_one : ∀ g : localGal F ι, Kummer.symbol hζ₂ t (resK F ι g) = 1 := by
      intro g
      have hdec := ((Kummer.symbol hζ₂ t).match_hecke.localInfo ι).decomposition
      have hmem : Kummer.symbol hζ₂ t (resK F ι g) ∈
          Set.range ((Kummer.symbol hζ₂ t).hecke.component v') := by
        rw [← hdec]; exact ⟨g, rfl⟩
      rcases hmem with ⟨y, hy⟩
      exact hy.symm.trans (hcomp_one y)
    obtain ⟨s, hs⟩ := (fin_algebraUnits_isSquare_iff_symbol_resK_eq_one hζ₂ t ι).mpr hres_one
    have hmk1 : (QuotientGroup.mk (v'.algebraUnits t) : Descent.Classes v'.Completion) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨s, hs⟩
    rw [hc_eq, hmk1, ofMul_one]

/-- Finiteness and exact local index cardinality of `Additive (Descent.Classes v.Completion)`
at every place `v : Place F`: `Nat.card (Additive (Descent.Classes v.Completion)) * v.abv 2 ^ v.deg = 4`. -/
theorem card_localClasses_mul_abv_two
    {F : IntermediateField ℚ ℂ} [NumberField F] (v : Place F) :
    (Nat.card (Additive (Descent.Classes v.Completion)) : ℝ) * v.abv 2 ^ v.deg = 4 := by
  have heq : Nat.card (Additive (Descent.Classes v.Completion)) =
      (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range.index := rfl
  rw [heq]
  rcases v with w | w
  · rw [Place.deg_inf, show (Place.inf w).abv (2 : F) = (2 : ℝ) from w.map_natCast 2]
    rcases w.isReal_or_isComplex with hw | hw
    · have hker : (powMonoidHom 2 : (Place.inf w).Completionˣ →* _).range =
          (Place.Infinity.sign w).ker :=
        Subgroup.ext fun x ↦ (Place.Infinity.sign_square_iff w x).symm
      rw [hker, Place.Infinity.index_ker_sign, ite_eq_left hw,
        show w.mult = 1 from InfinitePlace.mult_isReal ⟨w, hw⟩]
      norm_num
    · have htop : (powMonoidHom 2 : (Place.inf w).Completionˣ →* _).range = ⊤ :=
        top_unique fun x _ ↦ Place.Infinity.exists_pow w x
          (Place.Infinity.sign_complex hw x) two_ne_zero
      rw [htop, Subgroup.index_top,
        show w.mult = 2 from InfinitePlace.mult_isComplex ⟨w, hw⟩]
      norm_num
  · have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    have habv : (Place.fin w).abv (2 : F) =
        ((w.resPrime.val : ℝ) ^ padicValNat w.resPrime.val 2)⁻¹ := by
      have he := (show PPlace F w.resPrime.val from ⟨w, rfl⟩).abv_ratCast ((2 : ℕ) : ℚ)
      rw [Rat.cast_natCast, Rat.cast_natCast,
        Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr two_ne_zero),
        Padic.valuation_natCast, zpow_neg, zpow_natCast] at he
      exact he
    have hζ₂_loc : IsPrimitiveRoot (-1 : (Place.fin w).Completion) 2 :=
      isPrimitiveRoot_neg_one_two
    rw [habv, Place.deg_fin, w.index_pow_range two_ne_zero, hζ₂_loc.card_rootsOfUnity]
    push_cast
    have hp_pos : (0 : ℝ) < w.resPrime.val := Nat.cast_pos.mpr w.resPrime.property.pos
    rw [inv_pow]
    field_simp
    norm_num

theorem finite_localClasses
    {F : IntermediateField ℚ ℂ} [NumberField F] (v : Place F) :
    Finite (Additive (Descent.Classes v.Completion)) := by
  refine Nat.finite_of_card_ne_zero ?_
  intro h0
  have hc := card_localClasses_mul_abv_two v
  rw [h0, Nat.cast_zero, zero_mul] at hc
  norm_num at hc

/-- General orthogonal-complement cardinality theorem for any symmetric nondegenerate `ZMod 2`-pairing
on a finite additive abelian group `G`: `Nat.card H * Nat.card (H^⊥) = Nat.card G` and `(H^⊥)^⊥ = H`. -/
def zmod2Orthogonal {G : Type*} [AddGroup G]
    (B : G →+ G →+ ZMod 2) (H : AddSubgroup G) : AddSubgroup G where
  carrier := {x | ∀ h ∈ H, B x h = 0}
  zero_mem' h _ := by simp
  add_mem' hx hy h hh := by simp [hx h hh, hy h hh]
  neg_mem' hx h hh := by simp [hx h hh]

theorem card_mul_card_zmod2Orthogonal
    {G : Type*} [AddGroup G] [Finite G]
    (B : G →+ G →+ ZMod 2)
    (_hsym : ∀ x y, B x y = B y x)
    (hnondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (H : AddSubgroup G) :
    Nat.card H * Nat.card (zmod2Orthogonal B H) = Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let res : G →+ (H →+ ZMod 2) :=
    { toFun := fun x ↦ (B x).comp H.subtype
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp }
  have hker : res.ker = zmod2Orthogonal B H := by
    ext x
    simp [res, zmod2Orthogonal, AddMonoidHom.ext_iff]
  have h2kill : ∀ x : G, (2 : ℕ) • x = 0 := by
    intro x
    apply hnondeg
    intro y
    rw [map_nsmul, AddMonoidHom.nsmul_apply, two_nsmul]
    exact CharTwo.add_self_eq_zero (B x y)
  have hneg : ∀ x : G, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h2kill x)
  let addCommG : AddCommGroup G :=
    { ‹AddGroup G› with
      add_comm := fun a b ↦ by
        have h1 := hneg (a + b)
        rw [neg_add_rev, hneg b, hneg a] at h1
        exact h1.symm }
  let _ : AddCommGroup G := addCommG
  let modG : Module (ZMod 2) G :=
    { smul := fun c x ↦ c.val • x
      one_smul := fun x ↦ by change (1 : ℕ) • x = x; exact one_nsmul x
      mul_smul := fun c₁ c₂ x ↦ by
        change (c₁ * c₂).val • x = c₁.val • (c₂.val • x)
        rw [← mul_nsmul', ZMod.val_mul]
        have hdiv := Nat.mod_add_div (c₁.val * c₂.val) 2
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h2kill x, smul_zero, add_zero]
      smul_zero := fun c ↦ by change c.val • (0 : G) = 0; exact nsmul_zero c.val
      smul_add := fun c x y ↦ nsmul_add x y c.val
      add_smul := fun c₁ c₂ x ↦ by
        change (c₁ + c₂).val • x = c₁.val • x + c₂.val • x
        rw [← add_nsmul, ZMod.val_add]
        have hdiv := Nat.mod_add_div (c₁.val + c₂.val) 2
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, h2kill x, smul_zero, add_zero]
      zero_smul := fun x ↦ zero_nsmul x }
  let _ : Module (ZMod 2) G := modG
  let Hsub : Submodule (ZMod 2) G :=
    { H with
      smul_mem' := fun c _ hx ↦ H.nsmul_mem hx c.val }
  let Bₗ : G →ₗ[ZMod 2] (G →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x ↦
        { toFun := B x
          map_add' := map_add (B x)
          map_smul' := fun c y ↦ by
            change B x (c.val • y) = c * B x y
            rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        change B (x + y) z = B x z + B y z
        rw [map_add]; rfl
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
        change B (c.val • x) z = c * B x z
        rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val] }
  have hB_inj : Function.Injective Bₗ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact hnondeg x fun y ↦ LinearMap.congr_fun hx y
  have hB_bij : Function.Bijective Bₗ := by
    let bG := Module.Basis.ofVectorSpace (ZMod 2) G
    have : Finite (G →ₗ[ZMod 2] ZMod 2) :=
      Finite.of_equiv _ bG.dualBasis.equivFun.symm.toEquiv
    let _ : Fintype (G →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    have hcard_eq : Fintype.card G = Fintype.card (G →ₗ[ZMod 2] ZMod 2) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr bG.equivFun.toEquiv, Nat.card_congr bG.dualBasis.equivFun.toEquiv]
    exact (Fintype.bijective_iff_injective_and_card Bₗ).mpr ⟨hB_inj, hcard_eq⟩
  obtain ⟨Ksub, hK⟩ := Hsub.exists_isCompl
  have hres_surj : Function.Surjective res := by
    intro φ
    let φₗ : Hsub →ₗ[ZMod 2] ZMod 2 :=
      { toFun := φ
        map_add' := map_add φ
        map_smul' := fun c y ↦ by
          change φ (c.val • y) = c * φ y
          rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
    let Φₗ : G →ₗ[ZMod 2] ZMod 2 := φₗ.comp (Hsub.projectionOnto Ksub hK)
    obtain ⟨x, hx⟩ := hB_bij.2 Φₗ
    refine ⟨x, AddMonoidHom.ext fun y ↦ ?_⟩
    change (Bₗ x) (y : G) = φₗ ⟨y.1, y.2⟩
    rw [hx]
    change φₗ (Hsub.projectionOnto Ksub hK (y : G)) = φₗ ⟨y.1, y.2⟩
    rw [Submodule.projectionOnto_apply_left hK ⟨y.1, y.2⟩]
  have hcard_dualH : Nat.card (H →+ ZMod 2) = Nat.card H := by
    have hequiv : (H →+ ZMod 2) ≃ (Hsub →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun φ ↦
          { toFun := φ
            map_add' := map_add φ
            map_smul' := fun c y ↦ by
              change φ (c.val • y) = c * φ y
              rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
        invFun := fun φₗ ↦ φₗ.toAddMonoidHom
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let bH := Module.Basis.ofVectorSpace (ZMod 2) Hsub
    have hH_eq : Nat.card H = Nat.card Hsub := rfl
    rw [Nat.card_congr hequiv, hH_eq,
      Nat.card_congr bH.equivFun.toEquiv, Nat.card_congr bH.dualBasis.equivFun.toEquiv]
  have hlag := AddSubgroup.card_mul_index res.ker
  have hidx : res.ker.index = Nat.card (H →+ ZMod 2) := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hres_surj, AddSubgroup.card_top]
  rw [hidx, hker, hcard_dualH] at hlag
  linarith [hlag]

theorem zmod2Orthogonal_zmod2Orthogonal
    {G : Type*} [AddGroup G] [Finite G]
    (B : G →+ G →+ ZMod 2)
    (hsym : ∀ x y, B x y = B y x)
    (hnondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (H : AddSubgroup G) :
    zmod2Orthogonal B (zmod2Orthogonal B H) = H := by
  have hle : H ≤ zmod2Orthogonal B (zmod2Orthogonal B H) := by
    intro h hh x hx
    rw [hsym]
    exact hx h hh
  have hc1 := card_mul_card_zmod2Orthogonal B hsym hnondeg H
  have hc2 := card_mul_card_zmod2Orthogonal B hsym hnondeg (zmod2Orthogonal B H)
  have hpos : 0 < Nat.card (zmod2Orthogonal B H) := Nat.card_pos
  have hcard_eq : Nat.card H = Nat.card (zmod2Orthogonal B (zmod2Orthogonal B H)) := by
    nlinarith
  exact (AddSubgroup.eq_of_le_of_card_ge hle hcard_eq.ge).symm

theorem zmod2Orthogonal_sup
    {G : Type*} [AddGroup G]
    (B : G →+ G →+ ZMod 2) (H₁ H₂ : AddSubgroup G) :
    zmod2Orthogonal B (H₁ ⊔ H₂) = zmod2Orthogonal B H₁ ⊓ zmod2Orthogonal B H₂ := by
  ext x
  constructor
  · intro hx
    exact ⟨fun a ha ↦ hx a ((le_sup_left : H₁ ≤ H₁ ⊔ H₂) ha),
      fun b hb ↦ hx b ((le_sup_right : H₂ ≤ H₁ ⊔ H₂) hb)⟩
  · rintro ⟨hx₁, hx₂⟩
    let kerX : AddSubgroup G :=
      { carrier := {y | B x y = 0}
        zero_mem' := map_zero (B x)
        add_mem' := fun hy₁ hy₂ ↦ by
          change B x (_ + _) = 0
          rw [map_add, hy₁, hy₂, add_zero]
        neg_mem' := fun hy ↦ by
          change B x (-_) = 0
          rw [map_neg, hy, neg_zero] }
    have h₁ : H₁ ≤ kerX := fun a ha ↦ hx₁ a ha
    have h₂ : H₂ ≤ kerX := fun b hb ↦ hx₂ b hb
    exact fun y hy ↦ sup_le h₁ h₂ hy

theorem card_sup_mul_card_inf_of_zmod2Pairing
    {G : Type*} [AddGroup G] [Finite G]
    (B : G →+ G →+ ZMod 2)
    (hnondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (H₁ H₂ : AddSubgroup G) :
    Nat.card ↥(H₁ ⊔ H₂) * Nat.card ↥(H₁ ⊓ H₂) = Nat.card H₁ * Nat.card H₂ := by
  have h2kill : ∀ x : G, (2 : ℕ) • x = 0 := by
    intro x
    apply hnondeg
    intro y
    rw [map_nsmul, AddMonoidHom.nsmul_apply, two_nsmul]
    exact CharTwo.add_self_eq_zero (B x y)
  have hneg : ∀ x : G, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h2kill x)
  have hcomm : ∀ a b : G, a + b = b + a := fun a b ↦ by
    have h1 := hneg (a + b)
    rw [neg_add_rev, hneg b, hneg a] at h1
    exact h1.symm
  have hswap4 : ∀ a b c d : G, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d ↦ by
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, hcomm b c, add_assoc]
  let S : AddSubgroup G :=
    { carrier := {z | ∃ a ∈ H₁, ∃ b ∈ H₂, a + b = z}
      zero_mem' := ⟨0, H₁.zero_mem, 0, H₂.zero_mem, add_zero 0⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, H₁.add_mem ha₁ ha₂, b₁ + b₂, H₂.add_mem hb₁ hb₂,
          (hswap4 a₁ b₁ a₂ b₂).symm⟩
      neg_mem' := fun hz ↦ by rwa [hneg] }
  have hsup_le_S : H₁ ⊔ H₂ ≤ S :=
    sup_le (fun a ha ↦ ⟨a, ha, 0, H₂.zero_mem, add_zero a⟩)
      (fun b hb ↦ ⟨0, H₁.zero_mem, b, hb, zero_add b⟩)
  let sumHom : (H₁ × H₂) →+ ↥(H₁ ⊔ H₂) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1,
        (H₁ ⊔ H₂).add_mem ((le_sup_left : H₁ ≤ H₁ ⊔ H₂) p.1.2)
          ((le_sup_right : H₂ ≤ H₁ ⊔ H₂) p.2.2)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun p q ↦ Subtype.ext (hswap4 p.1.1 q.1.1 p.2.1 q.2.1) }
  have hsum_surj : Function.Surjective sumHom := by
    rintro ⟨y, hy⟩
    rcases hsup_le_S hy with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hker_equiv : Nat.card sumHom.ker = Nat.card ↥(H₁ ⊓ H₂) := by
    refine Nat.card_congr
      { toFun := fun k ↦ ⟨k.1.1.1, k.1.1.2, ?_⟩
        invFun := fun x ↦ ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, H₂.neg_mem x.2.2⟩),
          Subtype.ext (add_neg_cancel x.1)⟩
        left_inv := fun k ↦ by
          have hk0 : k.1.1.1 + k.1.2.1 = 0 := congrArg Subtype.val k.2
          have hk2 : k.1.2.1 = -k.1.1.1 := eq_neg_of_add_eq_zero_right hk0
          exact Subtype.ext (Prod.ext rfl (Subtype.ext hk2.symm))
        right_inv := fun _ ↦ rfl }
    have hk0 : k.1.1.1 + k.1.2.1 = 0 := congrArg Subtype.val k.2
    have hk1 : k.1.1.1 = -k.1.2.1 := eq_neg_of_add_eq_zero_left hk0
    rw [hk1]
    exact H₂.neg_mem k.1.2.2
  have hlag := AddSubgroup.card_mul_index sumHom.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsum_surj, AddSubgroup.card_top,
    hker_equiv, Nat.card_prod] at hlag
  linarith

/-- Every element in `Additive (Descent.Classes K)` is its own additive inverse (`2 • c = 0`). -/
theorem additive_descentClasses_neg_eq_self {K : Type*} [Field K]
    (c : Additive (Descent.Classes K)) :
    -c = c := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  have hc : c = Additive.ofMul (QuotientGroup.mk u) := Additive.toMul.injective hu.symm
  rw [hc, ← ofMul_inv, ← QuotientGroup.mk_inv]
  congr 1
  rw [QuotientGroup.eq]
  exact ⟨u, by change u ^ 2 = (u⁻¹)⁻¹ * u; rw [inv_inv, sq]⟩

/-- Any `AddMonoidHom` from an `AddZeroClass` into `Additive (Descent.Classes K)` has an
`AddSubgroup` range with underlying set `Set.range f`. -/
def descentClassesRangeSubgroup {K A : Type*} [Field K] [AddZeroClass A]
    (f : A →+ Additive (Descent.Classes K)) :
    AddSubgroup (Additive (Descent.Classes K)) where
  carrier := Set.range f
  zero_mem' := ⟨0, map_zero f⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add f x y⟩
  neg_mem' := by
    rintro c hc
    rwa [additive_descentClasses_neg_eq_self]

/-- **Exact All-Place Local Kummer Orthogonality (`Milne ADT Lemma I.7.1`, Including `v ∣ 2`!)**:
At **100% of places `v : Place F`** (real, complex, odd finite, and ramified dyadic finite),
the orthogonal complement of `im(δ_{φ, F_v})` under `localHilbertPairing v` is *identically*
`im(δ_{φ̂, F_v})`. -/
theorem localHilbertOrthogonal_twoIsogenyKummer_eq_dual
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (v : Place F) :
    have h2v : (2 : v.Completion) ≠ 0 := two_ne_zero
    have hbv : algebraMap F v.Completion b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
    have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
      have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
          (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
    zmod2Orthogonal (G := Additive (Descent.Classes v.Completion)) (localHilbertPairing v)
      (descentClassesRangeSubgroup (twoIsogenyKummerHom h2v hbv hdv)) =
      descentClassesRangeSubgroup (dualTwoIsogenyKummerHom h2v hbv hdv) := by
  intro h2v hbv hdv
  have : Finite (Additive (Descent.Classes v.Completion)) := finite_localClasses v
  have hsym : ∀ x y, localHilbertPairing v x y = localHilbertPairing v y x :=
    localHilbertFun_comm
  have hnondeg : ∀ x, (∀ y, localHilbertPairing v x y = 0) → x = 0 :=
    fun _ hx ↦ localHilbertPairing_nondegenerate v hx
  let Hφ := descentClassesRangeSubgroup (twoIsogenyKummerHom h2v hbv hdv)
  let Hφ' := descentClassesRangeSubgroup (dualTwoIsogenyKummerHom h2v hbv hdv)
  have hle : Hφ' ≤ zmod2Orthogonal (localHilbertPairing v) Hφ := by
    intro c hc d hd
    exact (localHilbertFun_eq_zero_iff c d).mpr
      (localCompletion_classHilbertOrthogonal_dualKummer_kummer hb hdisc v c hc d hd)
  have hcard_orth := card_mul_card_zmod2Orthogonal (localHilbertPairing v) hsym hnondeg Hφ
  have hcard_cls := card_localClasses_mul_abv_two v
  have hcard_prod := localTwoIsogenyKummerCard_mul_dual_eq_four_div_abv_two hb hdisc v
  have habv_pos : 0 < v.abv 2 ^ v.deg :=
    pow_pos (v.abv.pos (by norm_num)) _
  have hprod_eq_cls :
      localTwoIsogenyKummerCard hb hdisc v * localDualTwoIsogenyKummerCard hb hdisc v =
        Nat.card (Additive (Descent.Classes v.Completion)) := by
    apply (Nat.cast_injective (R := ℝ))
    apply mul_right_cancel₀ habv_pos.ne'
    rw [Nat.cast_mul, hcard_cls]
    have h4 := congrArg (· * (v.abv 2 ^ v.deg)) hcard_prod
    change (localTwoIsogenyKummerCard hb hdisc v : ℝ) *
        (localDualTwoIsogenyKummerCard hb hdisc v : ℝ) * (v.abv 2 ^ v.deg) =
      4 / (v.abv 2 ^ v.deg) * (v.abv 2 ^ v.deg) at h4
    rw [div_mul_cancel₀ _ habv_pos.ne'] at h4
    exact h4
  have hrange_card₁ : Nat.card Hφ = localTwoIsogenyKummerCard hb hdisc v := rfl
  have hrange_card₂ : Nat.card Hφ' = localDualTwoIsogenyKummerCard hb hdisc v := rfl
  rw [hrange_card₁, ← hprod_eq_cls] at hcard_orth
  have hpos₁ : 0 < localTwoIsogenyKummerCard hb hdisc v := by
    rw [← hrange_card₁]; exact Nat.card_pos
  have hcard_dual_eq :
      Nat.card Hφ' = Nat.card (zmod2Orthogonal (localHilbertPairing v) Hφ) := by
    rw [hrange_card₂]
    exact Nat.eq_of_mul_eq_mul_left hpos₁ hcard_orth.symm
  exact (AddSubgroup.eq_of_le_of_card_ge hle hcard_dual_eq.ge).symm

end LocalHilbertPairingAndKummerOrthogonality

/-! ## 2. Global Greenberg–Wiles / Poitou–Tate `2`-Isogeny Selmer Ratio -/

section GlobalGreenbergWilesSelmerRatio

/-- Local restriction homomorphism `Additive (Descent.Classes F) →+ Additive (Descent.Classes v.Completion)`
at any place `v : Place F`. -/
def localClassRestriction
    {F : IntermediateField ℚ ℂ} [NumberField F] (v : Place F) :
    Additive (Descent.Classes F) →+ Additive (Descent.Classes v.Completion) :=
  (QuotientGroup.map (Descent.squares F) (Descent.squares v.Completion) v.algebraUnits
    (by
      rintro _ ⟨u, rfl⟩
      exact ⟨v.algebraUnits u, (map_pow v.algebraUnits u 2).symm⟩)).toAdditive

/-- Local `2`-isogeny Kummer image subgroup in `Additive (Descent.Classes v.Completion)`. -/
def localTwoIsogenyKummerSubgroup
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (v : Place F) :
    AddSubgroup (Additive (Descent.Classes v.Completion)) :=
  have h2v : (2 : v.Completion) ≠ 0 := two_ne_zero
  have hbv : algebraMap F v.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
  have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
    have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
  descentClassesRangeSubgroup (twoIsogenyKummerHom h2v hbv hdv)

/-- Local dual `2`-isogeny Kummer image subgroup in `Additive (Descent.Classes v.Completion)`. -/
def localDualTwoIsogenyKummerSubgroup
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (v : Place F) :
    AddSubgroup (Additive (Descent.Classes v.Completion)) :=
  have h2v : (2 : v.Completion) ≠ 0 := two_ne_zero
  have hbv : algebraMap F v.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
  have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
    have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
  descentClassesRangeSubgroup (dualTwoIsogenyKummerHom h2v hbv hdv)

theorem zmod2Orthogonal_localTwoIsogenyKummerSubgroup
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (v : Place F) :
    zmod2Orthogonal (localHilbertPairing v) (localTwoIsogenyKummerSubgroup hb hdisc v) =
      localDualTwoIsogenyKummerSubgroup hb hdisc v :=
  localHilbertOrthogonal_twoIsogenyKummer_eq_dual hb hdisc v

/-- Concrete global `φ`-Selmer group inside `Additive (Descent.Classes F)`:
classes whose local restriction lies in `im(δ_{φ, F_v})` at **every** place `v : Place F`. -/
def ConcreteTwoIsogenySelmer
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    AddSubgroup (Additive (Descent.Classes F)) :=
  ⨅ v : Place F, (localTwoIsogenyKummerSubgroup hb hdisc v).comap (localClassRestriction v)

/-- Concrete global dual `φ̂`-Selmer group inside `Additive (Descent.Classes F)`:
classes whose local restriction lies in `im(δ_{φ̂, F_v})` at **every** place `v : Place F`. -/
def ConcreteDualTwoIsogenySelmer
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    AddSubgroup (Additive (Descent.Classes F)) :=
  ⨅ v : Place F, (localDualTwoIsogenyKummerSubgroup hb hdisc v).comap (localClassRestriction v)

/-- Valuation parity homomorphism `ordModTwo z : Additive (Descent.Classes (Place.fin z).Completion) →+ ZMod 2`
sending `[u]` to `(z.ord u : ZMod 2)`. -/
def ordModTwo
    {F : IntermediateField ℚ ℂ} [NumberField F] (z : FinPlace F) :
    Additive (Descent.Classes (Place.fin z).Completion) →+ ZMod 2 :=
  AddMonoidHom.mk'
    (fun c ↦ Quotient.lift (fun u : (Place.fin z).Completionˣ ↦ (z.ord u : ZMod 2))
      (fun u₁ u₂ h ↦ by
        obtain ⟨w, hw⟩ := (QuotientGroup.eq (s := Descent.squares (Place.fin z).Completion)).mp
          (Quotient.sound h)
        have hu₂ : u₂ = u₁ * w ^ 2 := by
          change w ^ 2 = u₁⁻¹ * u₂ at hw
          rw [hw, mul_inv_cancel_left]
        change (z.ord u₁ : ZMod 2) = (z.ord u₂ : ZMod 2)
        rw [hu₂, z.ord_mul, sq, z.ord_mul]
        push_cast
        have h20 : (2 : ZMod 2) = 0 := by decide
        have : (z.ord w : ZMod 2) + (z.ord w : ZMod 2) = 2 * (z.ord w : ZMod 2) := by ring
        rw [this, h20, zero_mul, add_zero])
      (Additive.toMul c))
    (fun c₁ c₂ ↦ by
      obtain ⟨u₁, h₁⟩ := QuotientGroup.mk_surjective (Additive.toMul c₁)
      obtain ⟨u₂, h₂⟩ := QuotientGroup.mk_surjective (Additive.toMul c₂)
      have hc₁ : c₁ = Additive.ofMul (QuotientGroup.mk u₁) := Additive.toMul.injective h₁.symm
      have hc₂ : c₂ = Additive.ofMul (QuotientGroup.mk u₂) := Additive.toMul.injective h₂.symm
      have hc₁₂ : c₁ + c₂ = Additive.ofMul (QuotientGroup.mk (u₁ * u₂)) := by
        rw [hc₁, hc₂, ← ofMul_mul, QuotientGroup.mk_mul]
      rw [hc₁₂, hc₁, hc₂]
      change (z.ord (u₁ * u₂) : ZMod 2) = (z.ord u₁ : ZMod 2) + (z.ord u₂ : ZMod 2)
      rw [z.ord_mul, Int.cast_add])

theorem ordModTwo_mk_eq_zero_iff
    {F : IntermediateField ℚ ℂ} [NumberField F] (z : FinPlace F)
    (u : (Place.fin z).Completionˣ) :
    ordModTwo z (Additive.ofMul (QuotientGroup.mk u)) = 0 ↔ (2 : ℤ) ∣ z.ord u := by
  change (z.ord u : ZMod 2) = 0 ↔ (2 : ℤ) ∣ z.ord u
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (z.ord u) 2

/-- Kernel `AddSubgroup` of `ordModTwo z` inside `Additive (Descent.Classes (Place.fin z).Completion)`. -/
def kerOrdModTwo
    {F : IntermediateField ℚ ℂ} [NumberField F] (z : FinPlace F) :
    AddSubgroup (Additive (Descent.Classes (Place.fin z).Completion)) where
  carrier := {c | ordModTwo z c = 0}
  zero_mem' := map_zero (ordModTwo z)
  add_mem' hx hy := by
    change ordModTwo z (_ + _) = 0
    rw [map_add, hx, hy, add_zero]
  neg_mem' hx := by
    change ordModTwo z (-_) = 0
    rwa [additive_descentClasses_neg_eq_self]

private theorem card_ker_ordModTwo_of_odd
    {F : IntermediateField ℚ ℂ} [NumberField F] (z : FinPlace F)
    (hodd : z.resPrime.val ≠ 2) :
    Nat.card (kerOrdModTwo z) = 2 := by
  have : Finite (Additive (Descent.Classes (Place.fin z).Completion)) :=
    finite_localClasses (.fin z)
  have : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  have habv1 : (Place.fin z).abv (2 : F) = 1 := by
    have he := (show PPlace F z.resPrime.val from ⟨z, rfl⟩).abv_ratCast ((2 : ℕ) : ℚ)
    rw [Rat.cast_natCast, Rat.cast_natCast,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr two_ne_zero),
      Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd (fun hd ↦ hodd ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left z.resPrime.property.ne_one)),
      Nat.cast_zero, neg_zero, zpow_zero] at he
    exact he
  have hcls4 : Nat.card (Additive (Descent.Classes (Place.fin z).Completion)) = 4 := by
    have hc := card_localClasses_mul_abv_two (.fin z)
    rw [habv1, one_pow, mul_one] at hc
    exact_mod_cast hc
  let u₀ : Additive (Descent.Classes (Place.fin z).Completion) :=
    Additive.ofMul (QuotientGroup.mk z.uniformizer)
  have hu₀_ord : ordModTwo z u₀ = 1 := by
    change (z.ord z.uniformizer : ZMod 2) = 1
    rw [z.ord_uniformizer, Int.cast_one]
  have hu₀_add_self : u₀ + u₀ = 0 := by
    change Additive.ofMul (QuotientGroup.mk z.uniformizer) +
      Additive.ofMul (QuotientGroup.mk z.uniformizer) = 0
    rw [← ofMul_mul, ← QuotientGroup.mk_mul, ← sq]
    have hmk1 : (QuotientGroup.mk (z.uniformizer ^ 2) :
        Descent.Classes (Place.fin z).Completion) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨z.uniformizer, rfl⟩
    rw [hmk1, ofMul_one]
  have hadd_u₀_cancel : ∀ w : Additive (Descent.Classes (Place.fin z).Completion),
      w + u₀ + u₀ = w := by
    intro w
    obtain ⟨uw, huw⟩ := QuotientGroup.mk_surjective (Additive.toMul w)
    have hw_eq : w = Additive.ofMul (QuotientGroup.mk uw) := Additive.toMul.injective huw.symm
    rw [hw_eq]
    change Additive.ofMul (QuotientGroup.mk uw) +
      Additive.ofMul (QuotientGroup.mk z.uniformizer) +
      Additive.ofMul (QuotientGroup.mk z.uniformizer) =
      Additive.ofMul (QuotientGroup.mk uw)
    rw [← ofMul_mul, ← ofMul_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [QuotientGroup.eq]
    exact ⟨z.uniformizer⁻¹, by
      change (z.uniformizer⁻¹) ^ 2 = (uw * z.uniformizer * z.uniformizer)⁻¹ * uw
      group⟩
  have hadd_zero_cancel : ∀ w : Additive (Descent.Classes (Place.fin z).Completion),
      w + 0 + 0 = w := by
    intro w
    obtain ⟨uw, huw⟩ := QuotientGroup.mk_surjective (Additive.toMul w)
    have hw_eq : w = Additive.ofMul (QuotientGroup.mk uw) := Additive.toMul.injective huw.symm
    rw [hw_eq, ← ofMul_one, ← ofMul_mul, ← ofMul_mul,
      ← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_one, mul_one]
  let splitEquiv :
      (kerOrdModTwo z × ZMod 2) ≃ Additive (Descent.Classes (Place.fin z).Completion) :=
    { toFun := fun p ↦ p.1.1 + if p.2 = 0 then 0 else u₀
      invFun := fun x ↦
        (⟨x + if ordModTwo z x = 0 then 0 else u₀, by
            change ordModTwo z (x + if ordModTwo z x = 0 then 0 else u₀) = 0
            rw [map_add]
            have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
            rcases h01 (ordModTwo z x) with hx0 | hx1
            · simp [hx0]
            · have h10 : (1 : ZMod 2) ≠ 0 := by decide
              rw [hx1, ite_eq_right h10, hu₀_ord]
              decide⟩,
          ordModTwo z x)
      left_inv := fun ⟨⟨k, hk⟩, c⟩ ↦ by
        have hk0 : ordModTwo z k = 0 := hk
        have hord : ordModTwo z (k + if c = 0 then 0 else u₀) = c := by
          rw [map_add, hk0, zero_add]
          have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
          rcases h01 c with rfl | rfl
          · simp
          · have h10 : (1 : ZMod 2) ≠ 0 := by decide
            rw [ite_eq_right h10, hu₀_ord]
        refine Prod.ext (Subtype.ext ?_) hord
        dsimp
        rw [hord]
        by_cases hc0 : c = 0
        · rw [ite_eq_left hc0]; exact hadd_zero_cancel k
        · rw [ite_eq_right hc0]; exact hadd_u₀_cancel k
      right_inv := fun x ↦ by
        dsimp
        by_cases hx0 : ordModTwo z x = 0
        · rw [ite_eq_left hx0]; exact hadd_zero_cancel x
        · rw [ite_eq_right hx0]; exact hadd_u₀_cancel x }
  have hprod := Nat.card_congr splitEquiv
  rw [Nat.card_prod, show Nat.card (ZMod 2) = 2 by simp, hcls4] at hprod
  omega

/-- At any finite place `z : FinPlace F` where `‖A‖ ≤ 1` and `‖B‖ = 1` (`A² - 4 B ≠ 0`), every
class in `im(dualTwoIsogenyKummerHom)` on `E_{A, B}(F_z)` has even `z`-valuation. -/
private theorem dualKummer_le_ker_ordModTwo_of_good
    {F : IntermediateField ℚ ℂ} [NumberField F] (z : FinPlace F)
    {A B : (Place.fin z).Completion}
    (hB_norm : ‖B‖ = 1) (hA_norm : ‖A‖ ≤ 1)
    (hB : B ≠ 0) (hdisc : A ^ 2 - 4 * B ≠ 0) :
    descentClassesRangeSubgroup
      (dualTwoIsogenyKummerHom (two_ne_zero : (2 : (Place.fin z).Completion) ≠ 0) hB hdisc) ≤
      kerOrdModTwo z := by
  rintro _ ⟨P, rfl⟩
  change ordModTwo z _ = 0
  rcases P with _ | ⟨x, y, hns⟩
  · change ordModTwo z (dualTwoIsogenyKummerHom _ hB hdisc 0) = 0
    rw [map_zero, map_zero]
  · have heq := (twoIsogenyCurve_nonsingular_iff two_ne_zero hB hdisc x y).mp hns
    change ordModTwo z (Additive.ofMul (twoIsogenySelfKummerFun (Point.some x y hns))) = 0
    dsimp [twoIsogenySelfKummerFun]
    by_cases hx : x = 0
    · rw [ite_eq_left hx]
      have hmk : Descent.classOf B = QuotientGroup.mk (Units.mk0 B hB) := by
        simp [Descent.classOf, hB]
      rw [hmk, ordModTwo_mk_eq_zero_iff]
      have hord0 : z.ord (Units.mk0 B hB) = 0 :=
        (z.ord_eq_iff (Units.mk0 B hB) 0).mpr (by simpa using hB_norm)
      rw [hord0]
      exact dvd_zero 2
    · rw [ite_eq_right hx]
      let ux : (Place.fin z).Completionˣ := Units.mk0 x hx
      have hmk : Descent.classOf x = QuotientGroup.mk ux := by
        simp [Descent.classOf, hx, ux]
      rw [hmk, ordModTwo_mk_eq_zero_iff]
      let k : ℤ := z.ord ux
      have hx_norm : ‖x‖ = z.step ^ (-k) := z.norm_eq ux
      have hstep : 1 < z.step := z.one_lt_step
      have hstep_pos : 0 < z.step := z.step_pos
      rcases lt_trichotomy k 0 with hk_neg | hk0 | hk_pos
      · -- `k < 0`: `x^3` strictly dominates `A x^2 + B x`
        have hx3 : ‖x ^ 3‖ = z.step ^ (-3 * k) := by
          rw [norm_pow, hx_norm, ← zpow_natCast, ← zpow_mul]
          congr 1; omega
        have hAx2 : ‖A * x ^ 2‖ ≤ z.step ^ (-2 * k) := by
          rw [norm_mul, norm_pow, hx_norm, ← zpow_natCast, ← zpow_mul]
          calc ‖A‖ * z.step ^ (-k * (2 : ℕ))
              ≤ 1 * z.step ^ (-2 * k) := by
                refine mul_le_mul hA_norm ?_ (zpow_nonneg hstep_pos.le _) zero_le_one
                exact le_of_eq (by congr 1; omega)
            _ = z.step ^ (-2 * k) := one_mul _
        have hBx : ‖B * x‖ ≤ z.step ^ (-2 * k) := by
          rw [norm_mul, hB_norm, one_mul, hx_norm]
          exact zpow_le_zpow_right₀ hstep.le (by omega)
        have hrest_lt : ‖A * x ^ 2 + B * x‖ < ‖x ^ 3‖ := by
          calc ‖A * x ^ 2 + B * x‖
              ≤ max ‖A * x ^ 2‖ ‖B * x‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ z.step ^ (-2 * k) := max_le hAx2 hBx
            _ < z.step ^ (-3 * k) := zpow_lt_zpow_right₀ hstep (by omega)
            _ = ‖x ^ 3‖ := hx3.symm
        have hy2_norm : ‖y ^ 2‖ = z.step ^ (-3 * k) := by
          rw [heq, add_assoc,
            IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_lt.ne',
            max_eq_left hrest_lt.le, hx3]
        have hy_ne : y ≠ 0 := by
          rintro rfl
          rw [zero_pow two_ne_zero, norm_zero] at hy2_norm
          exact (zpow_pos hstep_pos (-3 * k)).ne' hy2_norm.symm
        let uy : (Place.fin z).Completionˣ := Units.mk0 y hy_ne
        have hord_y2 : z.ord (uy ^ 2) = 3 * k := by
          rw [z.ord_eq_iff]
          simpa [uy, Units.val_pow_eq_pow_val, neg_mul] using hy2_norm
        have h2y : 2 * z.ord uy = 3 * k := by
          rw [sq, z.ord_mul] at hord_y2; linarith
        refine ⟨2 * k - z.ord uy, ?_⟩
        change k = 2 * (2 * k - z.ord uy)
        linarith
      · rw [show z.ord ux = 0 from hk0]
        exact dvd_zero 2
      · -- `0 < k`: `B x` strictly dominates `x^3 + A x^2`
        have hBx : ‖B * x‖ = z.step ^ (-k) := by
          rw [norm_mul, hB_norm, one_mul, hx_norm]
        have hx3 : ‖x ^ 3‖ ≤ z.step ^ (-2 * k) := by
          rw [norm_pow, hx_norm, ← zpow_natCast, ← zpow_mul]
          exact zpow_le_zpow_right₀ hstep.le (by omega)
        have hAx2 : ‖A * x ^ 2‖ ≤ z.step ^ (-2 * k) := by
          rw [norm_mul, norm_pow, hx_norm, ← zpow_natCast, ← zpow_mul]
          calc ‖A‖ * z.step ^ (-k * (2 : ℕ))
              ≤ 1 * z.step ^ (-2 * k) := by
                refine mul_le_mul hA_norm ?_ (zpow_nonneg hstep_pos.le _) zero_le_one
                exact le_of_eq (by congr 1; omega)
            _ = z.step ^ (-2 * k) := one_mul _
        have hrest_lt : ‖x ^ 3 + A * x ^ 2‖ < ‖B * x‖ := by
          calc ‖x ^ 3 + A * x ^ 2‖
              ≤ max ‖x ^ 3‖ ‖A * x ^ 2‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ z.step ^ (-2 * k) := max_le hx3 hAx2
            _ < z.step ^ (-k) := zpow_lt_zpow_right₀ hstep (by omega)
            _ = ‖B * x‖ := hBx.symm
        have hy2_norm : ‖y ^ 2‖ = z.step ^ (-k) := by
          rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_lt.ne,
            max_eq_right hrest_lt.le, hBx]
        have hy_ne : y ≠ 0 := by
          rintro rfl
          rw [zero_pow two_ne_zero, norm_zero] at hy2_norm
          exact (zpow_pos hstep_pos (-k)).ne' hy2_norm.symm
        let uy : (Place.fin z).Completionˣ := Units.mk0 y hy_ne
        have hord_y2 : z.ord (uy ^ 2) = k := by
          rw [z.ord_eq_iff]
          simpa [uy, Units.val_pow_eq_pow_val] using hy2_norm
        refine ⟨z.ord uy, ?_⟩
        rw [sq, z.ord_mul] at hord_y2
        change k = 2 * z.ord uy
        linarith

/-- At any odd finite place `z : FinPlace F` (`z ∤ 2`) where `‖a‖_z ≤ 1`, `‖b‖_z = 1`, and
`‖a² - 4 b‖_z = 1`, **both** `im(δ_{φ, F_z})` and `im(δ_{φ̂, F_z})` equal `kerOrdModTwo z`,
both have cardinality `2`, and `Vol_z(E') = Vol_z(E)`. -/
private theorem odd_good_kummer_eq_ker_ordModTwo
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (z : FinPlace F) (hodd : z.resPrime.val ≠ 2)
    (ha_norm : ‖algebraMap F (Place.fin z).Completion a‖ ≤ 1)
    (hb_norm : ‖algebraMap F (Place.fin z).Completion b‖ = 1)
    (hd_norm : ‖algebraMap F (Place.fin z).Completion (a ^ 2 - 4 * b)‖ = 1) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    localTwoIsogenyKummerSubgroup hb hdisc (.fin z) = kerOrdModTwo z ∧
    localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z) = kerOrdModTwo z ∧
    localTwoIsogenyKummerCard hb hdisc (.fin z) = 2 ∧
    localDualTwoIsogenyKummerCard hb hdisc (.fin z) = 2 ∧
    (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal =
      (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal := by
  let _ : (twoIsogenyCurve F a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : (twoIsogenyCodomain F a b).IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  have : Finite (Additive (Descent.Classes (Place.fin z).Completion)) :=
    finite_localClasses (.fin z)
  have : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  have habv2_1 : (Place.fin z).abv (2 : F) = 1 := by
    have he := (show PPlace F z.resPrime.val from ⟨z, rfl⟩).abv_ratCast ((2 : ℕ) : ℚ)
    rw [Rat.cast_natCast, Rat.cast_natCast,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr two_ne_zero),
      Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd (fun hd ↦ hodd ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left z.resPrime.property.ne_one)),
      Nat.cast_zero, neg_zero, zpow_zero] at he
    exact he
  have hnorm2_1 : ‖(2 : (Place.fin z).Completion)‖ = 1 := by
    rw [← map_ofNat (algebraMap F (Place.fin z).Completion) 2, Place.norm_algebraMap]
    exact habv2_1
  let az := algebraMap F (Place.fin z).Completion a
  let bz := algebraMap F (Place.fin z).Completion b
  have hdz_eq : algebraMap F (Place.fin z).Completion (a ^ 2 - 4 * b) = az ^ 2 - 4 * bz := by
    simp [az, bz, map_sub, map_pow, map_mul, map_ofNat]
  rw [hdz_eq] at hd_norm
  have hbz_ne : bz ≠ 0 :=
    (map_ne_zero_iff (algebraMap F (Place.fin z).Completion) (RingHom.injective _)).mpr hb
  have hdz_ne : az ^ 2 - 4 * bz ≠ 0 := by
    rw [← hdz_eq]
    exact (map_ne_zero_iff (algebraMap F (Place.fin z).Completion) (RingHom.injective _)).mpr hdisc
  have hdz'_ne : (-2 * az) ^ 2 - 4 * (az ^ 2 - 4 * bz) ≠ 0 :=
    twoIsogenyDualDisc_ne_zero two_ne_zero hbz_ne
  have hle_dual : localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z) ≤ kerOrdModTwo z :=
    dualKummer_le_ker_ordModTwo_of_good z hb_norm ha_norm hbz_ne hdz_ne
  have h2az_norm : ‖-2 * az‖ ≤ 1 := by
    rw [norm_mul, norm_neg, hnorm2_1, one_mul]; exact ha_norm
  have hle_prim : localTwoIsogenyKummerSubgroup hb hdisc (.fin z) ≤ kerOrdModTwo z :=
    dualKummer_le_ker_ordModTwo_of_good z hd_norm h2az_norm hdz_ne hdz'_ne
  have hker2 := card_ker_ordModTwo_of_odd z hodd
  have hc_prim_le : localTwoIsogenyKummerCard hb hdisc (.fin z) ≤ 2 := by
    have h1 : localTwoIsogenyKummerCard hb hdisc (.fin z) =
        Nat.card (localTwoIsogenyKummerSubgroup hb hdisc (.fin z)) := rfl
    rw [h1, ← hker2]
    exact AddSubgroup.card_le_of_le hle_prim
  have hc_dual_le : localDualTwoIsogenyKummerCard hb hdisc (.fin z) ≤ 2 := by
    have h2 : localDualTwoIsogenyKummerCard hb hdisc (.fin z) =
        Nat.card (localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z)) := rfl
    rw [h2, ← hker2]
    exact AddSubgroup.card_le_of_le hle_dual
  have hprod4 :
      localTwoIsogenyKummerCard hb hdisc (.fin z) *
        localDualTwoIsogenyKummerCard hb hdisc (.fin z) = 4 := by
    have hp := localTwoIsogenyKummerCard_mul_dual_eq_four_div_abv_two hb hdisc (.fin z)
    rw [habv2_1, one_pow, div_one] at hp
    exact_mod_cast hp
  have hc_prim_eq : localTwoIsogenyKummerCard hb hdisc (.fin z) = 2 := by
    have hcases : localTwoIsogenyKummerCard hb hdisc (.fin z) = 0 ∨
        localTwoIsogenyKummerCard hb hdisc (.fin z) = 1 ∨
        localTwoIsogenyKummerCard hb hdisc (.fin z) = 2 := by omega
    rcases hcases with h | h | h
    · rw [h, zero_mul] at hprod4; norm_num at hprod4
    · rw [h, one_mul] at hprod4; omega
    · exact h
  have hc_dual_eq : localDualTwoIsogenyKummerCard hb hdisc (.fin z) = 2 := by
    rw [hc_prim_eq] at hprod4; omega
  have heq_prim : localTwoIsogenyKummerSubgroup hb hdisc (.fin z) = kerOrdModTwo z :=
    AddSubgroup.eq_of_le_of_card_ge hle_prim (by rw [hker2]; exact hc_prim_eq.ge)
  have heq_dual : localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z) = kerOrdModTwo z :=
    AddSubgroup.eq_of_le_of_card_ge hle_dual (by rw [hker2]; exact hc_dual_eq.ge)
  have hvol := two_mul_finiteGaugeAt_twoIsogenyCodomain_eq_of_odd hb hdisc z hodd
  rw [hc_prim_eq, Nat.cast_ofNat] at hvol
  have hvol_eq : (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal =
      (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal := by linarith
  exact ⟨heq_prim, heq_dual, hc_prim_eq, hc_dual_eq, hvol_eq⟩

/-- Every `S`-unit index mod squares over a number field `F` satisfies
`(powMonoidHom 2 : SUnits F s →* SUnits F s).range.index = 2 ^ Nat.card (places F s)`
for any finite set of rational primes `s`. -/
private theorem index_squares_sUnits
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {s : Set Nat.Primes} (hs : s.Finite) :
    (powMonoidHom 2 : SUnits F s →* SUnits F s).range.index =
      2 ^ Nat.card (places F s) := by
  have _ : Finite (places F s) := places_finite hs
  let _ : Fintype (places F s) := Fintype.ofFinite (places F s)
  let Aug := Additive (SUnits F s) × ℤ
  have hroots : ∀ x : rootsOfUnity 2 F, x.val ∈ SUnits F s := by
    intro x
    refine mem_SUnits.mpr fun v _ ↦
      (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) two_ne_zero).mp ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, show x.val ^ 2 = 1 from x.property]
    exact map_one _
  have hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  have hcard_ker : Nat.card (nsmulAddMonoidHom (α := Aug) 2).ker = 2 := by
    refine Eq.trans (Nat.card_congr ?_) hζ₂.card_rootsOfUnity
    refine
      { toFun := fun x ↦ ⟨x.val.1.toMul.val,
          congrArg (fun u : Aug ↦ u.1.toMul.val) x.property⟩
        invFun := fun y ↦ ⟨(Additive.ofMul ⟨y.val, hroots y⟩, 0),
          Prod.ext (Additive.toMul.injective (Subtype.ext y.property)) (smul_zero 2)⟩
        left_inv := fun x ↦ by
          refine Subtype.ext (Prod.ext rfl ?_)
          change 0 = x.val.2
          exact nsmul_right_injective two_ne_zero
            ((smul_zero 2).trans (congrArg Prod.snd x.property).symm)
        right_inv := fun _ ↦ rfl }
  let i := (SUnits.augmented (K := F) (S := s)).toAddMonoidHom
  have _ : Finite (_ ⧸ i.range) := SUnits.augmented_cokernel_finite
  have h := nsmul_index_of_finite_coker 2 (nsmul_right_injective two_ne_zero)
    i SUnits.augmented_injective ⟨Nat.card_pos.ne'⟩
  rw [nsmul_index_prod, nsmul_index_pi_const, nsmul_index_int, hcard_ker] at h
  rw [Nat.card_eq_fintype_card]
  have hidx_eq : (powMonoidHom 2 : SUnits F s →* SUnits F s).range.index =
      (nsmulAddMonoidHom (α := Additive (SUnits F s)) 2).range.index := rfl
  rw [hidx_eq]
  exact mul_right_cancel₀ two_ne_zero h

/-- If `Idele.Clears F s` holds and `t : Fˣ` has even `z`-valuation at every finite place `z`
with `z.resPrime ∉ s`, then `[t]` is represented in `Descent.Classes F` by an `S`-unit
`a ∈ SUnits F s`. -/
private theorem exists_sUnit_rep_of_even_ord_outside
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {s : Set Nat.Primes} (hc : Idele.Clears F s) (t : Fˣ)
    (heven : ∀ z : FinPlace F, z.resPrime ∉ s →
      (2 : ℤ) ∣ z.ord ((Place.fin z).algebraUnits t)) :
    ∃ a : SUnits F s,
      (QuotientGroup.mk (a : Fˣ) : Descent.Classes F) = QuotientGroup.mk t := by
  let xFun : (v : Place F) → v.Completionˣ := fun v ↦
    match v with
    | .inf _ => 1
    | .fin z =>
        if z.resPrime ∈ s then 1
        else z.uniformizer ^ (z.ord ((Place.fin z).algebraUnits t) / 2)
  have hx_mem : ∀ᶠ v : Place F in Filter.cofinite, xFun v ∈ v.subgroup := by
    refine (Idele.diag t).2.mono fun v hv ↦ ?_
    rcases v with w | z
    · exact (Place.inf w).subgroup.one_mem
    · dsimp [xFun]
      split_ifs with hzs
      · exact (Place.fin z).subgroup.one_mem
      · have hord0 : z.ord ((Place.fin z).algebraUnits t) = 0 :=
          Idele.mem_subgroup_ord.mpr hv
        rw [hord0, EuclideanDomain.zero_div, zpow_zero]
        exact (Place.fin z).subgroup.one_mem
  let x : Idele F := ⟨xFun, hx_mem⟩
  obtain ⟨y, hy_res, u, hxu⟩ := hc.factor x
  let a_unit : Fˣ := t * (u⁻¹) ^ 2
  have ha_sunit : a_unit ∈ SUnits F s := by
    rw [← Idele.diag_mem_restricted, Idele.mem_level]
    rintro (_ | z) hv
    · exact (hv (inf_mem_places _)).elim
    · have hzs : z.resPrime ∉ s := fun h ↦ hv ((fin_mem_places z).mpr h)
      have hy_sub : y (.fin z) ∈ (Place.fin z).subgroup :=
        Idele.mem_level.mp hy_res (.fin z) hv
      have hy_ord0 : z.ord (y (.fin z)) = 0 := Idele.mem_subgroup_ord.mpr hy_sub
      have hx_eq : x (.fin z) = y (.fin z) * (Place.fin z).algebraUnits u :=
        congrArg (fun w : Idele F ↦ w (.fin z)) hxu
      have hx_ord : z.ord (x (.fin z)) = z.ord ((Place.fin z).algebraUnits u) := by
        rw [hx_eq, z.ord_mul, hy_ord0, zero_add]
      have hx_def : x (.fin z) =
          z.uniformizer ^ (z.ord ((Place.fin z).algebraUnits t) / 2) := by
        change xFun (.fin z) = _
        dsimp [xFun]; rw [ite_eq_right hzs]
      have hord_zpow : ∀ m : ℤ, z.ord (z.uniformizer ^ m) = m := by
        intro m
        have hm := map_zpow z.ordHom z.uniformizer m
        change Multiplicative.ofAdd (z.ord (z.uniformizer ^ m)) =
          Multiplicative.ofAdd (z.ord z.uniformizer) ^ m at hm
        rw [← ofAdd_zsmul, z.ord_uniformizer, zsmul_eq_mul, mul_one] at hm
        exact Multiplicative.ofAdd.injective hm
      rw [hx_def, hord_zpow] at hx_ord
      obtain ⟨k, hk⟩ := heven z hzs
      have hdiv2 : 2 * (z.ord ((Place.fin z).algebraUnits t) / 2) =
          z.ord ((Place.fin z).algebraUnits t) := by
        rw [hk, Int.mul_ediv_cancel_left k (by norm_num)]
      apply Idele.mem_subgroup_ord.mp
      change z.ord ((Place.fin z).algebraUnits (t * (u⁻¹) ^ 2)) = 0
      rw [map_mul, map_pow, map_inv, z.ord_mul, sq, z.ord_mul,
        show z.ord (((Place.fin z).algebraUnits u)⁻¹) = -z.ord ((Place.fin z).algebraUnits u) by
          have h1 := z.ord_mul ((Place.fin z).algebraUnits u) ((Place.fin z).algebraUnits u)⁻¹
          rw [mul_inv_cancel, z.ord_one] at h1; linarith,
        ← hx_ord]
      linarith [hdiv2]
  refine ⟨⟨a_unit, ha_sunit⟩, ?_⟩
  rw [QuotientGroup.eq]
  refine ⟨u, ?_⟩
  change u ^ 2 = a_unit⁻¹ * t
  dsimp [a_unit]
  group

/-- **Global Quadratic Hilbert Reciprocity on `S`-Units**:
Whenever `2 ∈ s` (`∀ p : Nat.Primes, p.val = 2 → p ∈ s`), for any two `S`-units
`a, b ∈ SUnits F s` (with `s.Finite`),
`∑ v : places F s, localHilbertPairing v.val [v.algebraUnits a] [v.algebraUnits b] = 0`. -/
private theorem sum_localHilbertPairing_sUnits_eq_zero
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {s : Set Nat.Primes} (hs : s.Finite)
    (h2s : ∀ p : Nat.Primes, p.val = 2 → p ∈ s)
    (a b : SUnits F s) :
    let _ : Fintype (places F s) := (places_finite (K := F) hs).fintype
    ∑ v : places F s,
      localHilbertPairing v.val
        (Additive.ofMul (QuotientGroup.mk (v.val.algebraUnits (a : Fˣ))))
        (Additive.ofMul (QuotientGroup.mk (v.val.algebraUnits (b : Fˣ)))) = 0 := by
  have : CFT.Reciprocity := ExtendedRiemannHypothesis.classFieldTheory.toReciprocity
  have hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  let _ : Fintype (places F s) := (places_finite (K := F) hs).fintype
  let ψ : Hecke F := (Kummer.symbol hζ₂ (a : Fˣ)).hecke
  -- Outside `places F s`, `ψ.component v (v.algebraUnits b) = 1`
  have h_outside : ∀ v : Place F, v ∉ places F s →
      ψ.component v (v.algebraUnits (b : Fˣ)) = 1 := by
    rintro (w | z) hv
    · exact (hv (inf_mem_places w)).elim
    · have hzs : z.resPrime ∉ s := fun h ↦ hv ((fin_mem_places z).mpr h)
      have hn2 : ¬ z.resPrime.val ∣ 2 := by
        intro hd
        have hp2 : z.resPrime.val = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left z.resPrime.property.ne_one
        exact hzs (h2s z.resPrime hp2)
      have ha_sub : (Place.fin z).algebraUnits (a : Fˣ) ∈ (Place.fin z).subgroup :=
        Idele.mem_level.mp ((Idele.diag_mem_restricted s (a : Fˣ)).mpr a.2) (.fin z) hv
      have hb_sub : (Place.fin z).algebraUnits (b : Fˣ) ∈ (Place.fin z).subgroup :=
        Idele.mem_level.mp ((Idele.diag_mem_restricted s (b : Fˣ)).mpr b.2) (.fin z) hv
      have ha_ord0 : z.ord ((Place.fin z).algebraUnits (a : Fˣ)) = 0 :=
        Idele.mem_subgroup_ord.mpr ha_sub
      have hunr : ψ.Unramified z :=
        Kummer.symbol_unramified hζ₂ (a : Fˣ) z hn2 (by rw [ha_ord0]; exact dvd_zero 2)
      exact hunr _ hb_sub
  -- Map `Idele.hasProd_single (Idele.diag (b : Fˣ))` by `ψ`
  have hprod_idele : HasProd (fun v : Place F ↦ ψ.component v (v.algebraUnits (b : Fˣ)))
      (ψ (Idele.diag (b : Fˣ))) :=
    (Idele.hasProd_single (Idele.diag (b : Fˣ))).map ψ.toChar.toMonoidHom ψ.continuous
  let S_finset : Finset (Place F) :=
    (Finset.univ : Finset (places F s)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hprod_S : HasProd (fun v : Place F ↦ ψ.component v (v.algebraUnits (b : Fˣ)))
      (∏ v ∈ S_finset, ψ.component v (v.algebraUnits (b : Fˣ))) := by
    unfold HasProd
    refine (tendsto_const_nhds
      (x := ∏ v ∈ S_finset, ψ.component v (v.algebraUnits (b : Fˣ)))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop S_finset] with T hT
    refine Finset.prod_subset hT fun v _ hvS ↦ ?_
    have hnot_s : v ∉ places F s := by
      intro hmem
      apply hvS
      simp [S_finset, hmem]
    exact h_outside v hnot_s
  have hprod_eq_one :
      (∏ v : places F s, ψ.component v.val (v.val.algebraUnits (b : Fˣ))) = 1 := by
    have huniq := hprod_S.unique hprod_idele
    rw [Hecke.apply_diag] at huniq
    simpa [S_finset, Finset.prod_map] using huniq
  -- Convert `∏ (-1)^{c_v} = 1` in `qbar` into `∑ c_v = 0` in `ZMod 2`
  have hsign_sum : ∀ {ι : Type} (U : Finset ι) (f : ι → ZMod 2),
      (∏ i ∈ U, (if f i = 0 then (1 : qbar) else (-1 : qbar))) =
        (if (∑ i ∈ U, f i) = 0 then (1 : qbar) else (-1 : qbar)) := by
    intro ι U f
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
        have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases h01 (f i) with hf | hf <;> rcases h01 (∑ j ∈ U, f j) with hs | hs
        · rw [hf, hs]; norm_num
        · rw [hf, hs]
          have h10' : (1 : ZMod 2) ≠ 0 := by decide
          simp [h10']
        · rw [hf, hs]
          have h10' : (1 : ZMod 2) ≠ 0 := by decide
          simp [h10']
        · rw [hf, hs]
          have h11 : (1 + 1 : ZMod 2) = 0 := by decide
          have h10' : (1 : ZMod 2) ≠ 0 := by decide
          simp [h11, h10']
  have hconv :
      (∏ v : places F s, ψ.component v.val (v.val.algebraUnits (b : Fˣ))) =
        (if (∑ v : places F s,
              localHilbertPairing v.val
                (Additive.ofMul (QuotientGroup.mk (v.val.algebraUnits (a : Fˣ))))
                (Additive.ofMul (QuotientGroup.mk (v.val.algebraUnits (b : Fˣ))))) = 0
         then (1 : qbar) else (-1 : qbar)) := by
    calc (∏ v : places F s, ψ.component v.val (v.val.algebraUnits (b : Fˣ)))
        = ∏ v : places F s,
            (if localHilbertPairing v.val
                  (Additive.ofMul (QuotientGroup.mk (v.val.algebraUnits (a : Fˣ))))
                  (Additive.ofMul (QuotientGroup.mk (v.val.algebraUnits (b : Fˣ)))) = 0
             then (1 : qbar) else (-1 : qbar)) := by
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            exact hecke_component_symbol_eq_ite_localHilbertFun hζ₂ (a : Fˣ) v.val
              (v.val.algebraUnits (b : Fˣ))
      _ = _ := hsign_sum Finset.univ _
  rw [hprod_eq_one] at hconv
  by_contra hne0
  rw [ite_eq_right hne0] at hconv
  norm_num at hconv

/-- Local Hasse–Weil Euler polynomial invariance at dyadic finite places (`z ∣ 2`) on
`(Place.fin z).Completion`. (Odd places `z ∤ 2` already satisfy this unconditionally by
`localPolynomial_twoIsogeny_eq_of_two_ne_zero`.) -/
def HasDyadicTwoIsogenyEulerEq (F : IntermediateField ℚ ℂ) [NumberField F] (a b : F) : Prop :=
  ∀ z : FinPlace F, z.resPrime.val = 2 →
    ((twoIsogenyCodomain F a b).baseChange (Place.fin z).Completion).localPolynomial
      (integers (Place.fin z).Completion) =
    ((twoIsogenyCurve F a b).baseChange (Place.fin z).Completion).localPolynomial
      (integers (Place.fin z).Completion)

set_option maxHeartbeats 800000 in
/-- **Global Greenberg–Wiles / Poitou–Tate `2`-Isogeny Selmer Ratio & Finite-Place Tamagawa Balance**:
Over every algebraic number field `F : IntermediateField ℚ ℂ`, the concrete Kummer Selmer groups
`ConcreteTwoIsogenySelmer F hb hdisc` and `ConcreteDualTwoIsogenySelmer F hb hdisc` are
**unconditionally finite**, and whenever `HasDyadicTwoIsogenyEulerEq F a b` holds at `z ∣ 2`
(so `2 · Vol_z(E') = #im(δ_{φ, F_z}) · Vol_z(E)` at *every* finite place `z : FinPlace F`,
including `z ∣ 2`), they satisfy:
`(Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) : ℝ) *
  (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
  (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal) =
(Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) : ℝ) *
  (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
  (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal)`. -/
theorem concreteTwoIsogenySelmer_poitouTate_balance
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    Finite (ConcreteTwoIsogenySelmer F hb hdisc) ∧
    Finite (ConcreteDualTwoIsogenySelmer F hb hdisc) ∧
    (HasDyadicTwoIsogenyEulerEq F a b →
      (Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) : ℝ) *
        (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
        (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal) =
      (Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) : ℝ) *
        (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
        (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal)) := by
  have : CFT.Reciprocity := ExtendedRiemannHypothesis.classFieldTheory.toReciprocity
  have hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  -- Step 1: Assemble a finite set of rational primes `s₀` outside which `z ∤ 2`, `‖a‖_z ≤ 1`,
  -- `‖b‖_z = 1`, `‖a² - 4 b‖_z = 1`, and `Vol_z(E) = Vol_z(E') = 1`.
  obtain ⟨sb, hsb, hb_res⟩ := Idele.exists_restricted (Idele.diag (Units.mk0 b hb))
  obtain ⟨sd, hsd, hd_res⟩ := Idele.exists_restricted (Idele.diag (Units.mk0 (a ^ 2 - 4 * b) hdisc))
  have hex_sa : ∃ sa : Set Nat.Primes, sa.Finite ∧
      ∀ z : FinPlace F, z.resPrime ∉ sa →
        ‖algebraMap F (Place.fin z).Completion a‖ ≤ 1 := by
    by_cases ha : a = 0
    · refine ⟨∅, Set.finite_empty, fun z _ ↦ ?_⟩
      rw [ha, map_zero, norm_zero]; exact zero_le_one
    · obtain ⟨sa, hsa, ha_res⟩ := Idele.exists_restricted (Idele.diag (Units.mk0 a ha))
      refine ⟨sa, hsa, fun z hz ↦ ?_⟩
      have ha_sunit : Units.mk0 a ha ∈ SUnits F sa :=
        (Idele.diag_mem_restricted sa _).mp ha_res
      have habv1 : z.abv a = 1 := mem_SUnits.mp ha_sunit z hz
      rw [Place.norm_algebraMap]; exact habv1.le
  obtain ⟨sa, hsa, ha_le1⟩ := hex_sa
  have hs2_fin : ({p : Nat.Primes | p.val = 2} : Set Nat.Primes).Finite := by
    refine ((Set.finite_singleton 2).preimage Subtype.val_injective.injOn).subset ?_
    intro p hp; exact hp
  have hfin_suppE :
      (Function.mulSupport (fun z : FinPlace F ↦ (finiteGaugeAt E z Set.univ).toReal)).Finite := by
    refine ((adelicLocalMass_finiteSupport E).preimage Place.fin_injective.injOn).subset ?_
    intro z hz h1
    change finiteGaugeAt E z Set.univ = 1 at h1
    apply hz; dsimp; rw [h1, ENNReal.toReal_one]
  have hfin_suppE' :
      (Function.mulSupport (fun z : FinPlace F ↦ (finiteGaugeAt E' z Set.univ).toReal)).Finite := by
    refine ((adelicLocalMass_finiteSupport E').preimage Place.fin_injective.injOn).subset ?_
    intro z hz h1
    change finiteGaugeAt E' z Set.univ = 1 at h1
    apply hz; dsimp; rw [h1, ENNReal.toReal_one]
  let s_vol : Set Nat.Primes :=
    (FinPlace.resPrime '' Function.mulSupport (fun z : FinPlace F ↦ (finiteGaugeAt E z Set.univ).toReal)) ∪
    (FinPlace.resPrime '' Function.mulSupport (fun z : FinPlace F ↦ (finiteGaugeAt E' z Set.univ).toReal))
  have hs_vol_fin : s_vol.Finite := (hfin_suppE.image _).union (hfin_suppE'.image _)
  let s₀ : Set Nat.Primes := {p : Nat.Primes | p.val = 2} ∪ sb ∪ sd ∪ sa ∪ s_vol
  have hs₀_fin : s₀.Finite := (((hs2_fin.union hsb).union hsd).union hsa).union hs_vol_fin
  obtain ⟨sc, hsc_fin, hc_sc⟩ := Idele.exists_clears F
  obtain ⟨s, hs_fin, hsub, hdet⟩ := Kummer.exists_detects (n := 2) hζ₂
    (hs₀_fin.union hsc_fin) (hc_sc.mono Set.subset_union_right)
  have hs₀_sub : s₀ ⊆ s := Set.Subset.trans Set.subset_union_left hsub
  have hc : Idele.Clears F s := hc_sc.mono (Set.Subset.trans Set.subset_union_right hsub)
  have h2s : ∀ p : Nat.Primes, p.val = 2 → p ∈ s := fun p hp ↦
    hs₀_sub (Or.inl (Or.inl (Or.inl (Or.inl hp))))
  -- Good behaviour at every `z : FinPlace F` with `z.resPrime ∉ s`
  have hgood_out : ∀ z : FinPlace F, z.resPrime ∉ s →
      localTwoIsogenyKummerSubgroup hb hdisc (.fin z) = kerOrdModTwo z ∧
      localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z) = kerOrdModTwo z ∧
      localTwoIsogenyKummerCard hb hdisc (.fin z) = 2 ∧
      localDualTwoIsogenyKummerCard hb hdisc (.fin z) = 2 ∧
      (finiteGaugeAt E' z Set.univ).toReal = (finiteGaugeAt E z Set.univ).toReal := by
    intro z hzs
    have hz_s0 : z.resPrime ∉ s₀ := fun h ↦ hzs (hs₀_sub h)
    have hodd : z.resPrime.val ≠ 2 := fun h2 ↦
      hz_s0 (Or.inl (Or.inl (Or.inl (Or.inl h2))))
    have hb_sunit : Units.mk0 b hb ∈ SUnits F sb :=
      (Idele.diag_mem_restricted sb _).mp hb_res
    have hd_sunit : Units.mk0 (a ^ 2 - 4 * b) hdisc ∈ SUnits F sd :=
      (Idele.diag_mem_restricted sd _).mp hd_res
    have hz_sb : z.resPrime ∉ sb := fun h ↦ hz_s0 (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hz_sd : z.resPrime ∉ sd := fun h ↦ hz_s0 (Or.inl (Or.inl (Or.inr h)))
    have hz_sa : z.resPrime ∉ sa := fun h ↦ hz_s0 (Or.inl (Or.inr h))
    have hb1 : ‖algebraMap F (Place.fin z).Completion b‖ = 1 := by
      rw [Place.norm_algebraMap]; exact mem_SUnits.mp hb_sunit z hz_sb
    have hd1 : ‖algebraMap F (Place.fin z).Completion (a ^ 2 - 4 * b)‖ = 1 := by
      rw [Place.norm_algebraMap]; exact mem_SUnits.mp hd_sunit z hz_sd
    exact odd_good_kummer_eq_ker_ordModTwo hb hdisc z hodd (ha_le1 z hz_sa) hb1 hd1
  -- Step 2: Finite abelian orthogonality in `Q_loc = ∀ v : places F s, Additive (Descent.Classes F_v)`
  let _ : Fintype (places F s) := (places_finite (K := F) hs_fin).fintype
  have _ : ∀ v : places F s, Finite (Additive (Descent.Classes v.val.Completion)) :=
    fun v ↦ finite_localClasses v.val
  let Qloc := ∀ v : places F s, Additive (Descent.Classes v.val.Completion)
  have _ : Finite Qloc := Pi.finite
  let B_S : Qloc →+ Qloc →+ ZMod 2 :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ v : places F s, localHilbertPairing v.val (x v) (y v)
          map_zero' := by
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            change localHilbertPairing v.val (x v) 0 = 0
            exact map_zero _
          map_add' := fun y₁ y₂ ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            exact map_add (localHilbertPairing v.val (x v)) (y₁ v) (y₂ v) }
      map_zero' := AddMonoidHom.ext fun y ↦ by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        change localHilbertPairing v.val 0 (y v) = 0
        rw [map_zero]; rfl
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
        change (∑ v : places F s, localHilbertPairing v.val (x₁ v + x₂ v) (y v)) =
          (∑ v : places F s, localHilbertPairing v.val (x₁ v) (y v)) +
            (∑ v : places F s, localHilbertPairing v.val (x₂ v) (y v))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_add]; rfl }
  have hBS_sym : ∀ x y : Qloc, B_S x y = B_S y x := by
    intro x y
    refine Finset.sum_congr rfl fun v _ ↦ localHilbertFun_comm (x v) (y v)
  have hBS_nondeg : ∀ x : Qloc, (∀ y : Qloc, B_S x y = 0) → x = 0 := by
    intro x hx
    funext v
    refine localHilbertPairing_nondegenerate v.val fun d ↦ ?_
    have hsingle := hx (Pi.single v d)
    dsimp [B_S] at hsingle
    rw [Finset.sum_eq_single v] at hsingle
    · simpa using hsingle
    · intro w _ hw
      rw [Pi.single_eq_of_ne hw, map_zero]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  -- Cardinality of `Qloc`: `#Qloc = (2 ^ #S)^2`
  have hcard_Qloc : Nat.card Qloc = (2 ^ Fintype.card (places F s)) ^ 2 := by
    let _ : ∀ v : places F s, Fintype (Additive (Descent.Classes v.val.Completion)) :=
      fun v ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    apply (Nat.cast_injective (R := ℝ))
    have habv_prod : (∏ v : places F s, v.val.abv (2 : F) ^ v.val.deg) = 1 := by
      rw [← finprod_eq_prod_of_fintype,
        finprod_set_coe_eq_finprod_mem (f := fun v : Place F ↦ v.abv (2 : F) ^ v.deg),
        finprod_mem_def, ← Place.finprod_abv_pow_deg (K := F) (two_ne_zero : (2 : F) ≠ 0)]
      refine finprod_congr fun v ↦ ?_
      by_cases hv : v ∈ places F s
      · rw [Set.mulIndicator_of_mem hv]
      · rw [Set.mulIndicator_of_notMem hv]
        rcases v with w | z
        · exact (hv (inf_mem_places w)).elim
        · have hzs : z.resPrime ∉ s := fun h ↦ hv ((fin_mem_places z).mpr h)
          have hodd : z.resPrime.val ≠ 2 := fun h2 ↦ hzs (h2s z.resPrime h2)
          have : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
          have he := (show PPlace F z.resPrime.val from ⟨z, rfl⟩).abv_ratCast ((2 : ℕ) : ℚ)
          rw [Rat.cast_natCast, Rat.cast_natCast,
            Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr two_ne_zero),
            Padic.valuation_natCast,
            padicValNat.eq_zero_of_not_dvd (fun hd ↦ hodd ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left z.resPrime.property.ne_one)),
            Nat.cast_zero, neg_zero, zpow_zero] at he
          change (Place.fin z).abv (2 : F) = 1 at he
          rw [he, one_pow]
    rw [Nat.cast_prod, ← mul_one (∏ _ : places F s, (_ : ℝ)), ← habv_prod,
      ← Finset.prod_mul_distrib]
    have h4 : ∀ v : places F s,
        (Fintype.card (Additive (Descent.Classes v.val.Completion)) : ℝ) *
          v.val.abv (2 : F) ^ v.val.deg = 4 := by
      intro v
      rw [← Nat.card_eq_fintype_card]
      exact card_localClasses_mul_abv_two v.val
    simp_rw [h4]
    rw [Finset.prod_const, Finset.card_univ]
    push_cast
    change (4 : ℝ) ^ Fintype.card (places F s) = ((2 : ℝ) ^ Fintype.card (places F s)) ^ 2
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  -- Subgroup `A = loc_S(SUnits / squares)` inside `Qloc`
  let Umod := Additive (SUnits F s ⧸ (powMonoidHom 2 : SUnits F s →* SUnits F s).range)
  have hcard_Umod : Nat.card Umod = 2 ^ Fintype.card (places F s) := by
    change (powMonoidHom 2 : SUnits F s →* SUnits F s).range.index = _
    rw [index_squares_sUnits hs_fin, Nat.card_eq_fintype_card]
  have _ : Finite Umod := Nat.finite_of_card_ne_zero (by rw [hcard_Umod]; positivity)
  let uToGlobal : Umod →+ Additive (Descent.Classes F) :=
    AddMonoidHom.mk'
      (QuotientGroup.map (powMonoidHom 2 : SUnits F s →* SUnits F s).range (Descent.squares F)
        (SUnits F s).subtype
        (by rintro _ ⟨u, rfl⟩; exact ⟨(u : Fˣ), rfl⟩)).toAdditive
      (map_add _)
  have huToGlobal_inj : Function.Injective uToGlobal := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    have hx_eq : x = Additive.ofMul (QuotientGroup.mk a) := Additive.toMul.injective ha.symm
    rw [hx_eq] at hx ⊢
    have hmk1 : (QuotientGroup.mk (a : Fˣ) : Descent.Classes F) = 1 :=
      Additive.ofMul.injective hx
    obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff (a : Fˣ)).mp hmk1
    obtain ⟨u, hu⟩ := (Kummer.unit_pow (K := F) (n := 2) (s := s) (a := a)).mpr ⟨w, hw⟩
    have h1 : (QuotientGroup.mk a : SUnits F s ⧸ (powMonoidHom 2).range) = 1 :=
      (QuotientGroup.eq_one_iff a).mpr ⟨u, hu⟩
    rw [h1, ofMul_one]
  let locS : Umod →+ Qloc :=
    AddMonoidHom.mk'
      (fun (u : Umod) (v : places F s) ↦ localClassRestriction v.val (uToGlobal u))
      (fun u₁ u₂ ↦ funext fun v ↦ by
        change localClassRestriction v.val (uToGlobal (u₁ + u₂)) =
          localClassRestriction v.val (uToGlobal u₁) + localClassRestriction v.val (uToGlobal u₂)
        rw [map_add, map_add])
  have hlocS_inj : Function.Injective locS := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    have hx_eq : x = Additive.ofMul (QuotientGroup.mk a) := Additive.toMul.injective ha.symm
    rw [hx_eq] at hx ⊢
    have hall : ∀ v : places F s, ∃ yv : v.val.Completionˣ,
        yv ^ 2 = v.val.algebraUnits (a : Fˣ) := by
      intro v
      have hv0 : localClassRestriction v.val (uToGlobal (Additive.ofMul (QuotientGroup.mk a))) = 0 :=
        congrFun hx v
      have hmk1 : (QuotientGroup.mk (v.val.algebraUnits (a : Fˣ)) :
          Descent.Classes v.val.Completion) = 1 :=
        Additive.ofMul.injective hv0
      exact (QuotientGroup.eq_one_iff _).mp hmk1
    choose yv hyv using hall
    obtain ⟨u, hu⟩ := hdet a ⟨yv, funext fun v ↦ hyv v⟩
    have h1 : (QuotientGroup.mk a : SUnits F s ⧸ (powMonoidHom 2).range) = 1 :=
      (QuotientGroup.eq_one_iff a).mpr ⟨u, hu⟩
    rw [h1, ofMul_one]
  let A : AddSubgroup Qloc :=
    { carrier := Set.range locS
      zero_mem' := ⟨0, map_zero locS⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add locS x y⟩
      neg_mem' := by
        rintro y ⟨x, rfl⟩
        refine ⟨x, funext fun v ↦ ?_⟩
        exact (additive_descentClasses_neg_eq_self _).symm }
  have hcard_A : Nat.card A = 2 ^ Fintype.card (places F s) := by
    let eA : Umod ≃ A :=
      { toFun := fun u ↦ ⟨locS u, ⟨u, rfl⟩⟩
        invFun := fun y ↦ y.2.choose
        left_inv := fun u ↦ hlocS_inj (⟨locS u, ⟨u, rfl⟩⟩ : A).2.choose_spec
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec }
    rw [← Nat.card_congr eA, hcard_Umod]
  -- `A^⊥ = A`
  have hA_le_orth : A ≤ zmod2Orthogonal B_S A := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    obtain ⟨a₁, ha₁⟩ := QuotientGroup.mk_surjective (Additive.toMul x₁)
    obtain ⟨a₂, ha₂⟩ := QuotientGroup.mk_surjective (Additive.toMul x₂)
    have hx₁ : x₁ = Additive.ofMul (QuotientGroup.mk a₁) := Additive.toMul.injective ha₁.symm
    have hx₂ : x₂ = Additive.ofMul (QuotientGroup.mk a₂) := Additive.toMul.injective ha₂.symm
    rw [hx₁, hx₂]
    exact sum_localHilbertPairing_sUnits_eq_zero hs_fin h2s a₁ a₂
  have hA_orth_eq : zmod2Orthogonal B_S A = A := by
    have hmul := card_mul_card_zmod2Orthogonal B_S hBS_sym hBS_nondeg A
    rw [hcard_A, hcard_Qloc, sq] at hmul
    have h2pos : 0 < 2 ^ Fintype.card (places F s) := by positivity
    have hc_eq : Nat.card (zmod2Orthogonal B_S A) = Nat.card A := by
      rw [hcard_A]
      exact Nat.eq_of_mul_eq_mul_left h2pos hmul
    exact (AddSubgroup.eq_of_le_of_card_ge hA_le_orth hc_eq.le).symm
  -- Subgroups `Bφ` and `Bφ'` inside `Qloc`
  let Bφ : AddSubgroup Qloc :=
    { carrier := {y | ∀ v : places F s, y v ∈ localTwoIsogenyKummerSubgroup hb hdisc v.val}
      zero_mem' := fun v ↦ (localTwoIsogenyKummerSubgroup hb hdisc v.val).zero_mem
      add_mem' := fun hy₁ hy₂ v ↦
        (localTwoIsogenyKummerSubgroup hb hdisc v.val).add_mem (hy₁ v) (hy₂ v)
      neg_mem' := fun hy v ↦
        (localTwoIsogenyKummerSubgroup hb hdisc v.val).neg_mem (hy v) }
  let Bφ' : AddSubgroup Qloc :=
    { carrier := {y | ∀ v : places F s, y v ∈ localDualTwoIsogenyKummerSubgroup hb hdisc v.val}
      zero_mem' := fun v ↦ (localDualTwoIsogenyKummerSubgroup hb hdisc v.val).zero_mem
      add_mem' := fun hy₁ hy₂ v ↦
        (localDualTwoIsogenyKummerSubgroup hb hdisc v.val).add_mem (hy₁ v) (hy₂ v)
      neg_mem' := fun hy v ↦
        (localDualTwoIsogenyKummerSubgroup hb hdisc v.val).neg_mem (hy v) }
  have hBφ_orth : zmod2Orthogonal B_S Bφ = Bφ' := by
    ext x
    constructor
    · intro hx v
      rw [← zmod2Orthogonal_localTwoIsogenyKummerSubgroup hb hdisc v.val]
      intro d hd
      have hsingle_mem : Pi.single v d ∈ Bφ := by
        intro w
        by_cases hw : w = v
        · subst hw; simpa using hd
        · rw [Pi.single_eq_of_ne hw]
          exact (localTwoIsogenyKummerSubgroup hb hdisc w.val).zero_mem
      have h0 := hx (Pi.single v d) hsingle_mem
      dsimp [B_S] at h0
      rw [Finset.sum_eq_single v] at h0
      · simpa using h0
      · intro w _ hw
        rw [Pi.single_eq_of_ne hw, map_zero]
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    · intro hx y hy
      dsimp [B_S]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hv_orth := hx v
      rw [← zmod2Orthogonal_localTwoIsogenyKummerSubgroup hb hdisc v.val] at hv_orth
      exact hv_orth (y v) (hy v)
  have hcard_Bφ : Nat.card Bφ = ∏ v : places F s, localTwoIsogenyKummerCard hb hdisc v.val := by
    let eB : Bφ ≃ ∀ v : places F s, localTwoIsogenyKummerSubgroup hb hdisc v.val :=
      { toFun := fun y v ↦ ⟨y.1 v, y.2 v⟩
        invFun := fun f ↦ ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let _ : ∀ v : places F s, Fintype (localTwoIsogenyKummerSubgroup hb hdisc v.val) :=
      fun v ↦ Fintype.ofFinite _
    let _ : Fintype (∀ v : places F s, localTwoIsogenyKummerSubgroup hb hdisc v.val) :=
      Pi.instFintype
    rw [Nat.card_congr eB, Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    rfl
  -- Identify `ConcreteTwoIsogenySelmer` with `A ⊓ Bφ` and `ConcreteDualTwoIsogenySelmer` with `A ⊓ Bφ'`
  have hSel_equiv_prim :
      Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) = Nat.card ↥(A ⊓ Bφ) ∧
      Finite (ConcreteTwoIsogenySelmer F hb hdisc) := by
    have hsub_range : (ConcreteTwoIsogenySelmer F hb hdisc : Set _) ⊆ Set.range uToGlobal := by
      intro c hc_mem
      obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
      have hc_eq : c = Additive.ofMul (QuotientGroup.mk t) := Additive.toMul.injective ht.symm
      have heven : ∀ z : FinPlace F, z.resPrime ∉ s →
          (2 : ℤ) ∣ z.ord ((Place.fin z).algebraUnits t) := by
        intro z hzs
        have hmem := (AddSubgroup.mem_iInf.mp hc_mem) (.fin z)
        change localClassRestriction (.fin z) c ∈ localTwoIsogenyKummerSubgroup hb hdisc (.fin z) at hmem
        rw [(hgood_out z hzs).1, hc_eq] at hmem
        exact (ordModTwo_mk_eq_zero_iff z _).mp hmem
      obtain ⟨a_su, ha_su⟩ := exists_sUnit_rep_of_even_ord_outside hc t heven
      refine ⟨Additive.ofMul (QuotientGroup.mk a_su), ?_⟩
      rw [hc_eq]
      exact congrArg Additive.ofMul ha_su
    have hiff : ∀ u : Umod,
        uToGlobal u ∈ ConcreteTwoIsogenySelmer F hb hdisc ↔ locS u ∈ Bφ := by
      intro u
      constructor
      · intro hu v
        exact (AddSubgroup.mem_iInf.mp hu) v.val
      · intro hu
        unfold ConcreteTwoIsogenySelmer
        rw [AddSubgroup.mem_iInf]
        intro v
        by_cases hv : v ∈ places F s
        · exact hu ⟨v, hv⟩
        · rcases v with w | z
          · exact (hv (inf_mem_places w)).elim
          · have hzs : z.resPrime ∉ s := fun h ↦ hv ((fin_mem_places z).mpr h)
            change localClassRestriction (.fin z) (uToGlobal u) ∈
              localTwoIsogenyKummerSubgroup hb hdisc (.fin z)
            rw [(hgood_out z hzs).1]
            obtain ⟨a_su, ha_su⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
            have hu_eq : u = Additive.ofMul (QuotientGroup.mk a_su) :=
              Additive.toMul.injective ha_su.symm
            rw [hu_eq]
            change ordModTwo z (Additive.ofMul (QuotientGroup.mk ((Place.fin z).algebraUnits (a_su : Fˣ)))) = 0
            rw [ordModTwo_mk_eq_zero_iff]
            have ha_sub : (Place.fin z).algebraUnits (a_su : Fˣ) ∈ (Place.fin z).subgroup :=
              Idele.mem_level.mp ((Idele.diag_mem_restricted s (a_su : Fˣ)).mpr a_su.2) (.fin z) hv
            rw [Idele.mem_subgroup_ord.mpr ha_sub]
            exact dvd_zero 2
    -- Bijection between `ConcreteTwoIsogenySelmer` and `↥(A ⊓ Bφ)`
    let f_to : ConcreteTwoIsogenySelmer F hb hdisc → ↥(A ⊓ Bφ) := fun x ↦
      let u := (hsub_range x.2).choose
      have hu : uToGlobal u = x.1 := (hsub_range x.2).choose_spec
      ⟨locS u, ⟨⟨u, rfl⟩, (hiff u).mp (hu.symm ▸ x.2)⟩⟩
    have hf_bij : Function.Bijective f_to := by
      constructor
      · intro x₁ x₂ h
        have hu := hlocS_inj (congrArg Subtype.val h)
        apply Subtype.ext
        rw [← (hsub_range x₁.2).choose_spec, ← (hsub_range x₂.2).choose_spec, hu]
      · rintro ⟨y, ⟨u, rfl⟩, hyB⟩
        have hu_mem : uToGlobal u ∈ ConcreteTwoIsogenySelmer F hb hdisc := (hiff u).mpr hyB
        refine ⟨⟨uToGlobal u, hu_mem⟩, Subtype.ext ?_⟩
        dsimp [f_to]
        rw [huToGlobal_inj (hsub_range hu_mem).choose_spec]
    have hfin : Finite (ConcreteTwoIsogenySelmer F hb hdisc) :=
      Finite.of_equiv _ (Equiv.ofBijective f_to hf_bij).symm
    exact ⟨Nat.card_congr (Equiv.ofBijective f_to hf_bij), hfin⟩
  have hSel_equiv_dual :
      Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) = Nat.card ↥(A ⊓ Bφ') ∧
      Finite (ConcreteDualTwoIsogenySelmer F hb hdisc) := by
    have hsub_range : (ConcreteDualTwoIsogenySelmer F hb hdisc : Set _) ⊆ Set.range uToGlobal := by
      intro c hc_mem
      obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
      have hc_eq : c = Additive.ofMul (QuotientGroup.mk t) := Additive.toMul.injective ht.symm
      have heven : ∀ z : FinPlace F, z.resPrime ∉ s →
          (2 : ℤ) ∣ z.ord ((Place.fin z).algebraUnits t) := by
        intro z hzs
        have hmem := (AddSubgroup.mem_iInf.mp hc_mem) (.fin z)
        change localClassRestriction (.fin z) c ∈ localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z) at hmem
        rw [(hgood_out z hzs).2.1, hc_eq] at hmem
        exact (ordModTwo_mk_eq_zero_iff z _).mp hmem
      obtain ⟨a_su, ha_su⟩ := exists_sUnit_rep_of_even_ord_outside hc t heven
      refine ⟨Additive.ofMul (QuotientGroup.mk a_su), ?_⟩
      rw [hc_eq]
      exact congrArg Additive.ofMul ha_su
    have hiff : ∀ u : Umod,
        uToGlobal u ∈ ConcreteDualTwoIsogenySelmer F hb hdisc ↔ locS u ∈ Bφ' := by
      intro u
      constructor
      · intro hu v
        exact (AddSubgroup.mem_iInf.mp hu) v.val
      · intro hu
        unfold ConcreteDualTwoIsogenySelmer
        rw [AddSubgroup.mem_iInf]
        intro v
        by_cases hv : v ∈ places F s
        · exact hu ⟨v, hv⟩
        · rcases v with w | z
          · exact (hv (inf_mem_places w)).elim
          · have hzs : z.resPrime ∉ s := fun h ↦ hv ((fin_mem_places z).mpr h)
            change localClassRestriction (.fin z) (uToGlobal u) ∈
              localDualTwoIsogenyKummerSubgroup hb hdisc (.fin z)
            rw [(hgood_out z hzs).2.1]
            obtain ⟨a_su, ha_su⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
            have hu_eq : u = Additive.ofMul (QuotientGroup.mk a_su) :=
              Additive.toMul.injective ha_su.symm
            rw [hu_eq]
            change ordModTwo z (Additive.ofMul (QuotientGroup.mk ((Place.fin z).algebraUnits (a_su : Fˣ)))) = 0
            rw [ordModTwo_mk_eq_zero_iff]
            have ha_sub : (Place.fin z).algebraUnits (a_su : Fˣ) ∈ (Place.fin z).subgroup :=
              Idele.mem_level.mp ((Idele.diag_mem_restricted s (a_su : Fˣ)).mpr a_su.2) (.fin z) hv
            rw [Idele.mem_subgroup_ord.mpr ha_sub]
            exact dvd_zero 2
    let f_to : ConcreteDualTwoIsogenySelmer F hb hdisc → ↥(A ⊓ Bφ') := fun x ↦
      let u := (hsub_range x.2).choose
      have hu : uToGlobal u = x.1 := (hsub_range x.2).choose_spec
      ⟨locS u, ⟨⟨u, rfl⟩, (hiff u).mp (hu.symm ▸ x.2)⟩⟩
    have hf_bij : Function.Bijective f_to := by
      constructor
      · intro x₁ x₂ h
        have hu := hlocS_inj (congrArg Subtype.val h)
        apply Subtype.ext
        rw [← (hsub_range x₁.2).choose_spec, ← (hsub_range x₂.2).choose_spec, hu]
      · rintro ⟨y, ⟨u, rfl⟩, hyB⟩
        have hu_mem : uToGlobal u ∈ ConcreteDualTwoIsogenySelmer F hb hdisc := (hiff u).mpr hyB
        refine ⟨⟨uToGlobal u, hu_mem⟩, Subtype.ext ?_⟩
        dsimp [f_to]
        rw [huToGlobal_inj (hsub_range hu_mem).choose_spec]
    have hfin : Finite (ConcreteDualTwoIsogenySelmer F hb hdisc) :=
      Finite.of_equiv _ (Equiv.ofBijective f_to hf_bij).symm
    exact ⟨Nat.card_congr (Equiv.ofBijective f_to hf_bij), hfin⟩
  -- Step 3: Greenberg–Wiles orthogonality `(A ⊔ Bφ)^⊥ = A^⊥ ⊓ Bφ^⊥ = A ⊓ Bφ'`!
  have horth_sup : zmod2Orthogonal B_S (A ⊔ Bφ) = A ⊓ Bφ' := by
    rw [zmod2Orthogonal_sup, hA_orth_eq, hBφ_orth]
  have hsup_orth_card := card_mul_card_zmod2Orthogonal B_S hBS_sym hBS_nondeg (A ⊔ Bφ)
  rw [horth_sup] at hsup_orth_card
  -- Product formula `#(A ⊔ Bφ) * #(A ⊓ Bφ) = #A * #Bφ`
  have hsup_inf : Nat.card ↥(A ⊔ Bφ) * Nat.card ↥(A ⊓ Bφ) = Nat.card A * Nat.card Bφ :=
    card_sup_mul_card_inf_of_zmod2Pairing B_S hBS_nondeg A Bφ
  -- Combine `hsup_orth_card` and `hsup_inf`!
  have hGW_nat :
      Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) * 2 ^ Fintype.card (places F s) =
        Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) *
          ∏ v : places F s, localTwoIsogenyKummerCard hb hdisc v.val := by
    rw [hSel_equiv_prim.1, hSel_equiv_dual.1, ← hcard_Bφ]
    have h2pos : 0 < 2 ^ Fintype.card (places F s) := by positivity
    apply Nat.eq_of_mul_eq_mul_left h2pos
    have hsup_pos : 0 < Nat.card ↥(A ⊔ Bφ) := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left hsup_pos
    calc Nat.card ↥(A ⊔ Bφ) * (2 ^ Fintype.card (places F s) *
            (Nat.card ↥(A ⊓ Bφ) * 2 ^ Fintype.card (places F s)))
        = (Nat.card ↥(A ⊔ Bφ) * Nat.card ↥(A ⊓ Bφ)) *
            (2 ^ Fintype.card (places F s)) ^ 2 := by ring
      _ = (Nat.card A * Nat.card Bφ) * Nat.card Qloc := by rw [hsup_inf, hcard_Qloc]
      _ = (Nat.card ↥(A ⊔ Bφ) * Nat.card ↥(A ⊓ Bφ')) * (Nat.card A * Nat.card Bφ) := by
            rw [← hsup_orth_card]; ring
      _ = Nat.card ↥(A ⊔ Bφ) * (2 ^ Fintype.card (places F s) *
            (Nat.card ↥(A ⊓ Bφ') * Nat.card Bφ)) := by rw [hcard_A]; ring
  -- Step 4: Split `places F s` into `InfinitePlace F` and `S_fin = {z : FinPlace F // z.resPrime ∈ s}`,
  -- and substitute `2 * Vol_z(E') = #im(δ_{φ, z}) * Vol_z(E)` across `S_fin`!
  let Sfin := {z : FinPlace F // z.resPrime ∈ s}
  let eSplit : InfinitePlace F ⊕ Sfin ≃ places F s :=
    { toFun
      | .inl w => ⟨.inf w, inf_mem_places w⟩
      | .inr z => ⟨.fin z.1, (fin_mem_places z.1).mpr z.2⟩
      invFun := fun v ↦
        match hv : v.val, v.2 with
        | .inf w, _ => .inl w
        | .fin z, hz => .inr ⟨z, (fin_mem_places z).mp hz⟩
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
  have _ : Finite Sfin :=
    Finite.of_injective (fun z : Sfin ↦ eSplit (.inr z))
      (eSplit.injective.comp Sum.inr_injective)
  let _ : Fintype Sfin := Fintype.ofFinite Sfin
  have hcard_split : Fintype.card (places F s) =
      Fintype.card (InfinitePlace F) + Fintype.card Sfin := by
    rw [← Fintype.card_sum, Fintype.card_congr eSplit]
  have hprod_split :
      (∏ v : places F s, (localTwoIsogenyKummerCard hb hdisc v.val : ℝ)) =
        (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
          (∏ z : Sfin, (localTwoIsogenyKummerCard hb hdisc (.fin z.1) : ℝ)) := by
    rw [← eSplit.prod_comp, Fintype.prod_sum_type]
    rfl
  -- Finite-place volume product over `Sfin` equals full `finprod` over `FinPlace F`!
  let Sfin_set : Finset (FinPlace F) :=
    (Finset.univ : Finset Sfin).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsuppE_sub : Function.mulSupport (fun z : FinPlace F ↦ (finiteGaugeAt E z Set.univ).toReal) ⊆
      (Sfin_set : Set (FinPlace F)) := by
    intro z hz
    have hzs : z.resPrime ∈ s :=
      hs₀_sub (Or.inr (Or.inl ⟨z, hz, rfl⟩))
    have hmem : (⟨z, hzs⟩ : Sfin) ∈ (Finset.univ : Finset Sfin) := Finset.mem_univ _
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨z, hzs⟩, hmem, rfl⟩)
  have hsuppE'_sub : Function.mulSupport (fun z : FinPlace F ↦ (finiteGaugeAt E' z Set.univ).toReal) ⊆
      (Sfin_set : Set (FinPlace F)) := by
    intro z hz
    have hzs : z.resPrime ∈ s :=
      hs₀_sub (Or.inr (Or.inr ⟨z, hz, rfl⟩))
    have hmem : (⟨z, hzs⟩ : Sfin) ∈ (Finset.univ : Finset Sfin) := Finset.mem_univ _
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨z, hzs⟩, hmem, rfl⟩)
  have hfinprod_E :
      (∏ᶠ z : FinPlace F, (finiteGaugeAt E z Set.univ).toReal) =
        ∏ z : Sfin, (finiteGaugeAt E z.1 Set.univ).toReal := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsuppE_sub, Finset.prod_map]
    rfl
  have hfinprod_E' :
      (∏ᶠ z : FinPlace F, (finiteGaugeAt E' z Set.univ).toReal) =
        ∏ z : Sfin, (finiteGaugeAt E' z.1 Set.univ).toReal := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsuppE'_sub, Finset.prod_map]
    rfl
  refine ⟨hSel_equiv_prim.2, hSel_equiv_dual.2, fun hDyadic ↦ ?_⟩
  -- At every `z : Sfin`, `2 * Vol_z(E') = #im(δ_{φ, z}) * Vol_z(E)`!
  have hvol_Sfin :
      (2 : ℝ) ^ Fintype.card Sfin * (∏ z : Sfin, (finiteGaugeAt E' z.1 Set.univ).toReal) =
        (∏ z : Sfin, (localTwoIsogenyKummerCard hb hdisc (.fin z.1) : ℝ)) *
          (∏ z : Sfin, (finiteGaugeAt E z.1 Set.univ).toReal) := by
    have h2pow : (2 : ℝ) ^ Fintype.card Sfin = ∏ _z : Sfin, (2 : ℝ) := by simp
    rw [h2pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    by_cases hodd : z.1.resPrime.val ≠ 2
    · exact two_mul_finiteGaugeAt_twoIsogenyCodomain_eq_of_odd hb hdisc z.1 hodd
    · have h2_eq : z.1.resPrime.val = 2 := Decidable.of_not_not hodd
      have hz_all := (two_mul_finitePlaceEulerMass_mul_finiteGaugeAt_twoIsogenyCodomain_eq hb hdisc z.1).2
      let p : ℕ := z.1.resPrime.val
      let _ : Fact p.Prime := ⟨z.1.resPrime.property⟩
      let vp : PPlace F p := ⟨z.1, rfl⟩
      have hE_mass_pos : 0 < finitePlaceEulerMass E z.1 :=
        (finiteEulerMass_toReal_eq_finitePlaceEulerMass vp E (gaugeMinimalizingChangeAt vp E)).2
      have hmass_eq : finitePlaceEulerMass E' z.1 = finitePlaceEulerMass E z.1 := by
        unfold finitePlaceEulerMass
        dsimp only
        rw [hDyadic z.1 h2_eq]
      change 2 * finitePlaceEulerMass E' z.1 * (finiteGaugeAt E' z.1 Set.univ).toReal =
        (localTwoIsogenyKummerCard hb hdisc (.fin z.1) : ℝ) * finitePlaceEulerMass E z.1 *
          (finiteGaugeAt E z.1 Set.univ).toReal at hz_all
      rw [hmass_eq] at hz_all
      apply mul_left_cancel₀ hE_mass_pos.ne'
      linarith [hz_all]
  rw [hfinprod_E, hfinprod_E']
  have hGW_real :
      (Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) : ℝ) *
        ((2 : ℝ) ^ Fintype.card (InfinitePlace F) * (2 : ℝ) ^ Fintype.card Sfin) =
      (Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) : ℝ) *
        ((∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
          (∏ z : Sfin, (localTwoIsogenyKummerCard hb hdisc (.fin z.1) : ℝ))) := by
    have hcast : ((Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) *
        2 ^ Fintype.card (places F s) : ℕ) : ℝ) =
      ((Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) *
        ∏ v : places F s, localTwoIsogenyKummerCard hb hdisc v.val : ℕ) : ℝ) :=
      congrArg Nat.cast hGW_nat
    push_cast at hcast
    rw [hcard_split, pow_add, hprod_split] at hcast
    exact hcast
  have h2Sfin_ne : (2 : ℝ) ^ Fintype.card Sfin ≠ 0 := by positivity
  apply mul_left_cancel₀ h2Sfin_ne
  calc (2 : ℝ) ^ Fintype.card Sfin *
        ((Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) : ℝ) *
          (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
          (∏ z : Sfin, (finiteGaugeAt E' z.1 Set.univ).toReal))
      = (Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) : ℝ) *
          (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
          ((2 : ℝ) ^ Fintype.card Sfin * (∏ z : Sfin, (finiteGaugeAt E' z.1 Set.univ).toReal)) := by
            ring
    _ = ((Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) : ℝ) *
          ((∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
            (∏ z : Sfin, (localTwoIsogenyKummerCard hb hdisc (.fin z.1) : ℝ)))) *
          (∏ z : Sfin, (finiteGaugeAt E z.1 Set.univ).toReal) := by
            rw [hvol_Sfin]; ring
    _ = ((Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) : ℝ) *
          ((2 : ℝ) ^ Fintype.card (InfinitePlace F) * (2 : ℝ) ^ Fintype.card Sfin)) *
          (∏ z : Sfin, (finiteGaugeAt E z.1 Set.univ).toReal) := by
            rw [← hGW_real]
    _ = (2 : ℝ) ^ Fintype.card Sfin *
          ((Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) : ℝ) *
            (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
            (∏ z : Sfin, (finiteGaugeAt E z.1 Set.univ).toReal)) := by
            ring

end GlobalGreenbergWilesSelmerRatio

/-! ## 3. Galois `E[φ]` Cocycle Bridge and Unconditional Selmer–Tamagawa Master Balance -/

section CohomologicalSelmerBridgeAndPoitouTateDuality

private theorem affineCurveEqPointEquiv_some_coords
    {K : Type*} [Field K] [DecidableEq K]
    {U V : WeierstrassCurve.Affine K} (h : U = V) {x y : K} (hns : U.Nonsingular x y) :
    ∃ hnsV : V.Nonsingular x y,
      affineCurveEqPointEquiv h (Point.some x y hns) = Point.some (W' := V) x y hnsV := by
  subst h; exact ⟨hns, rfl⟩

private theorem twoIsogenyCurve_add_origin_coords_pub
    {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ hns' : (twoIsogenyCurve K a b).toAffine.Nonsingular (b / x) (-y * b / x ^ 2),
      (Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) +
        twoIsogenyOrigin h2 hb hdisc = Point.some (b / x) (-y * b / x ^ 2) hns' := by
  set E := (twoIsogenyCurve K a b).toAffine
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  have hns0 : E.Nonsingular 0 0 :=
    (twoIsogenyCurve_nonsingular_iff h2 hb hdisc 0 0).mpr (by ring)
  have hadd := Point.add_of_X_ne (W := E) (h₁ := hns) (h₂ := hns0) hx
  let ℓ := E.slope x 0 y 0
  have hℓ : ℓ = y / x := by
    dsimp [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    field_simp [hx]
    ring
  have hx' : E.addX x 0 ℓ = b / x := by
    simp only [WeierstrassCurve.Affine.addX, E, twoIsogenyCurve, hℓ]
    field_simp [hx]
    linear_combination heq
  have hy' : E.addY x 0 y ℓ = -y * b / x ^ 2 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx', hℓ,
      twoIsogenyCurve_negY]
    field_simp [hx]
    ring
  have hns_target : E.Nonsingular (b / x) (-y * b / x ^ 2) := by
    rw [← hx', ← hy']
    exact E.nonsingular_add hns hns0 fun h ↦ hx h.1
  refine ⟨hns_target, ?_⟩
  change (Point.some x y hns : E.Point) + Point.some 0 0 hns0 = _
  rw [hadd]
  simp only [Point.some.injEq]
  exact ⟨hx', hy'⟩

/-- Base-changed `2`-torsion kernel generator `(0, 0)` on `(twoIsogenyCurve F a b).toAffine ⁄ Ω`. -/
def baseChangedTwoIsogenyOrigin
    {F : Type*} [Field F] [CharZero F] (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point :=
  (affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω) a b))).symm
    (twoIsogenyOrigin
      (by
        rw [← map_ofNat (algebraMap F Ω) 2]
        exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero)
      ((map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb)
      (by
        have hm : algebraMap F Ω (a ^ 2 - 4 * b) =
            (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
          simp [map_sub, map_pow, map_mul, map_ofNat]
        rw [← hm]
        exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc))

private theorem baseChangedTwoIsogenyOrigin_eq_symm_origin
    {F : Type*} [Field F] [CharZero F] (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    have h2Ω : (2 : Ω) ≠ 0 := by
      rw [← map_ofNat (algebraMap F Ω) 2]
      exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
    have hbΩ : algebraMap F Ω b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
    have hdΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
      have hm : algebraMap F Ω (a ^ 2 - 4 * b) =
          (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
    baseChangedTwoIsogenyOrigin Ω hb hdisc =
      (affineCurveEqPointEquiv
        (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω) a b))).symm
        (twoIsogenyOrigin h2Ω hbΩ hdΩ) :=
  rfl

theorem baseChangedTwoIsogenyOrigin_ne_zero
    {F : Type*} [Field F] [CharZero F] (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    baseChangedTwoIsogenyOrigin Ω hb hdisc ≠ 0 := by
  unfold baseChangedTwoIsogenyOrigin
  rw [ne_eq, AddEquiv.map_eq_zero_iff]
  unfold twoIsogenyOrigin
  intro h0
  cases h0

theorem baseChangedTwoIsogenyOrigin_add_self
    {F : Type*} [Field F] [CharZero F] (Ω : Type*) [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    baseChangedTwoIsogenyOrigin Ω hb hdisc + baseChangedTwoIsogenyOrigin Ω hb hdisc = 0 := by
  unfold baseChangedTwoIsogenyOrigin
  rw [← map_add, twoIsogenyOrigin_add_self, map_zero]

theorem map_baseChangedTwoIsogenyOrigin
    {F Ω₁ Ω₂ : Type*} [Field F] [CharZero F] [Field Ω₁] [Field Ω₂]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [Algebra F Ω₁] [Algebra F Ω₂]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (σ : Ω₁ →ₐ[F] Ω₂) :
    Point.map (W' := (twoIsogenyCurve F a b).toAffine) σ
      (baseChangedTwoIsogenyOrigin Ω₁ hb hdisc) =
      baseChangedTwoIsogenyOrigin Ω₂ hb hdisc := by
  let e₁ := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω₁) a b))
  let e₂ := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω₂) a b))
  have he₁ : e₁ (baseChangedTwoIsogenyOrigin Ω₁ hb hdisc) =
      Point.some 0 0 ((twoIsogenyCurve_nonsingular_iff
        (by rw [← map_ofNat (algebraMap F Ω₁) 2]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr two_ne_zero)
        ((map_ne_zero_iff _ (RingHom.injective _)).mpr hb)
        (by
          have hm : algebraMap F Ω₁ (a ^ 2 - 4 * b) =
              (algebraMap F Ω₁ a) ^ 2 - 4 * algebraMap F Ω₁ b := by
            simp [map_sub, map_pow, map_mul, map_ofNat]
          rw [← hm]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hdisc)
        0 0).mpr (by ring)) := by
    change e₁ (e₁.symm _) = _
    exact e₁.apply_symm_apply _
  have he₂ : e₂ (baseChangedTwoIsogenyOrigin Ω₂ hb hdisc) =
      Point.some 0 0 ((twoIsogenyCurve_nonsingular_iff
        (by rw [← map_ofNat (algebraMap F Ω₂) 2]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr two_ne_zero)
        ((map_ne_zero_iff _ (RingHom.injective _)).mpr hb)
        (by
          have hm : algebraMap F Ω₂ (a ^ 2 - 4 * b) =
              (algebraMap F Ω₂ a) ^ 2 - 4 * algebraMap F Ω₂ b := by
            simp [map_sub, map_pow, map_mul, map_ofNat]
          rw [← hm]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hdisc)
        0 0).mpr (by ring)) := by
    change e₂ (e₂.symm _) = _
    exact e₂.apply_symm_apply _
  rcases hP₁ : baseChangedTwoIsogenyOrigin Ω₁ hb hdisc with _ | ⟨x₁, y₁, hns₁⟩
  · exact (baseChangedTwoIsogenyOrigin_ne_zero Ω₁ hb hdisc hP₁).elim
  · rw [hP₁] at he₁
    obtain ⟨_, h₁⟩ := affineCurveEqPointEquiv_some_coords
      (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω₁) a b)) hns₁
    rw [h₁, Point.some.injEq] at he₁
    rcases he₁ with ⟨rfl, rfl⟩
    apply e₂.injective
    rw [Point.map_some]
    obtain ⟨_, h₂⟩ := affineCurveEqPointEquiv_some_coords
      (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω₂) a b)) _
    rw [h₂, he₂, Point.some.injEq]
    exact ⟨map_zero σ, map_zero σ⟩

theorem ker_baseChangedTwoIsogenyHom_iff
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point) :
    baseChangedTwoIsogenyHom hb hdisc P = 0 ↔
      P = 0 ∨ P = baseChangedTwoIsogenyOrigin Ω hb hdisc := by
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap F Ω) 2]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  have hbΩ : algebraMap F Ω b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
  have hdΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
    have hm : algebraMap F Ω (a ^ 2 - 4 * b) =
        (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  let eE := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω) a b))
  let eE' := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := Ω) a b))
  have hφ_eq : baseChangedTwoIsogenyHom hb hdisc P =
      eE'.symm (twoIsogenyHom h2Ω hbΩ hdΩ (eE P)) := rfl
  rw [hφ_eq, AddEquiv.map_eq_zero_iff,
    baseChangedTwoIsogenyOrigin_eq_symm_origin Ω hb hdisc]
  constructor
  · intro h0
    rcases hp : eE P with _ | ⟨x, y, hns⟩
    · left; exact eE.injective (hp.trans (map_zero eE).symm)
    · rw [hp] at h0
      by_cases hx : x = 0
      · right
        have horig := twoIsogenyPoint_eq_origin_of_x_eq_zero h2Ω hbΩ hdΩ hns hx
        rw [horig] at hp
        exact eE.injective (hp.trans (eE.apply_symm_apply _).symm)
      · change twoIsogenyFun h2Ω hbΩ hdΩ (Point.some x y hns) = 0 at h0
        rw [twoIsogenyFun_some_of_ne_zero h2Ω hbΩ hdΩ hns hx] at h0
        cases h0
  · rintro (rfl | rfl)
    · rw [map_zero, map_zero]
    · rw [eE.apply_symm_apply]
      exact twoIsogenyFun_origin h2Ω hbΩ hdΩ

/-- Lift of a point `Q₀ : (twoIsogenyCodomain L a_L b_L).toAffine.Point` along `F → L → Ω` to
`((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point`. -/
private def liftCodomainPointToAlgClosure
    {F : Type*} [Field F] (L Ω : Type*) [Field L] [DecidableEq L] [Field Ω] [DecidableEq Ω]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    (a b : F)
    (Q₀ : (twoIsogenyCodomain L (algebraMap F L a) (algebraMap F L b)).toAffine.Point) :
    ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point :=
  Point.map (W' := (twoIsogenyCodomain F a b).toAffine) (IsScalarTower.toAlgHom F L Ω)
    ((affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := L) a b))).symm Q₀)

/-- **Universal Geometric `2`-Isogeny Preimage and Galois Kummer Twist Formula**:
For any tower `F → L → Ω` with `Ω` algebraically closed, any point
`Q₀ : (twoIsogenyCodomain L a_L b_L).toAffine.Point`, any `u : Lˣ` representing `δ_{φ, L}(Q₀)`,
and any square root `w : Ω` with `w ^ 2 = algebraMap L Ω (u : L)`, there exists
`P : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point` such that:
1. `baseChangedTwoIsogenyHom hb hdisc P = liftCodomainPointToAlgClosure L Ω a b Q₀`, and
2. for every `L`-algebra endomorphism `τ : Ω →ₐ[L] Ω`,
   `Point.map (τ.restrictScalars F) P - P =
     if τ w = w then 0 else baseChangedTwoIsogenyOrigin Ω hb hdisc`. -/
private theorem exists_preimage_and_twist_of_kummerRep
    {F L Ω : Type*} [Field F] [CharZero F] [Field L] [CharZero L] [DecidableEq L]
    [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q₀ : (twoIsogenyCodomain L (algebraMap F L a) (algebraMap F L b)).toAffine.Point)
    (u : Lˣ)
    (hu : Additive.ofMul (QuotientGroup.mk u) =
      twoIsogenyKummerHom (two_ne_zero : (2 : L) ≠ 0)
        ((map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr hb)
        (by
          have hm : algebraMap F L (a ^ 2 - 4 * b) =
              (algebraMap F L a) ^ 2 - 4 * algebraMap F L b := by
            simp [map_sub, map_pow, map_mul, map_ofNat]
          rw [← hm]
          exact (map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr hdisc) Q₀)
    (w : Ω) (hw : w ^ 2 = algebraMap L Ω (u : L)) :
    ∃ P : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point,
      baseChangedTwoIsogenyHom hb hdisc P = liftCodomainPointToAlgClosure L Ω a b Q₀ ∧
      ∀ τ : Ω →ₐ[L] Ω,
        Point.map (W' := (twoIsogenyCurve F a b).toAffine) (τ.restrictScalars F) P - P =
          if τ w = w then 0 else baseChangedTwoIsogenyOrigin Ω hb hdisc := by
  have h2L : (2 : L) ≠ 0 := two_ne_zero
  have hbL : algebraMap F L b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr hb
  have hdL : (algebraMap F L a) ^ 2 - 4 * algebraMap F L b ≠ 0 := by
    have hm : algebraMap F L (a ^ 2 - 4 * b) =
        (algebraMap F L a) ^ 2 - 4 * algebraMap F L b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F L) (RingHom.injective _)).mpr hdisc
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap F Ω) 2]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  have hbΩ : algebraMap F Ω b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
  have hdΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
    have hm : algebraMap F Ω (a ^ 2 - 4 * b) =
        (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  let aΩ := algebraMap F Ω a
  let bΩ := algebraMap F Ω b
  have haLΩ : algebraMap L Ω (algebraMap F L a) = aΩ :=
    (IsScalarTower.algebraMap_apply F L Ω a).symm
  have hbLΩ : algebraMap L Ω (algebraMap F L b) = bΩ :=
    (IsScalarTower.algebraMap_apply F L Ω b).symm
  let eE := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω) a b))
  let eE' := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := Ω) a b))
  have hmap_symm : ∀ (x y : Ω)
      (hns : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Nonsingular x y) (τ : Ω →ₐ[L] Ω),
      ∃ hnsτ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Nonsingular (τ x) (τ y),
        Point.map (W' := (twoIsogenyCurve F a b).toAffine) (τ.restrictScalars F)
          (eE.symm (Point.some x y hns)) = eE.symm (Point.some (τ x) (τ y) hnsτ) := by
    intro x y hns τ
    have hEq : ((twoIsogenyCurve F a b).baseChange Ω).toAffine =
        (twoIsogenyCurve Ω aΩ bΩ).toAffine :=
      congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq (Ω := Ω) a b)
    have hns₁ : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Nonsingular x y := by
      change ((twoIsogenyCurve F a b).baseChange Ω).toAffine.Nonsingular x y
      rwa [hEq]
    have h₁ : eE.symm (Point.some x y hns) =
        (Point.some x y hns₁ : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point) := by
      apply eE.injective
      rw [eE.apply_symm_apply]
      obtain ⟨_, hcoords⟩ := affineCurveEqPointEquiv_some_coords hEq hns₁
      exact hcoords.symm
    rw [h₁, Point.map_some]
    have hτx : (τ.restrictScalars F) x = τ x := rfl
    have hτy : (τ.restrictScalars F) y = τ y := rfl
    simp only [hτx, hτy]
    obtain ⟨hns₂, h₂⟩ := affineCurveEqPointEquiv_some_coords hEq _
    refine ⟨hns₂, ?_⟩
    apply eE.injective
    rw [h₂, eE.apply_symm_apply]
  have hφ_symm : ∀ (x y : Ω) (hns : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Nonsingular x y),
      eE' (baseChangedTwoIsogenyHom hb hdisc (eE.symm (Point.some x y hns))) =
        twoIsogenyFun h2Ω hbΩ hdΩ (Point.some x y hns) := by
    intro x y hns
    have hφ_eq : baseChangedTwoIsogenyHom hb hdisc (eE.symm (Point.some x y hns)) =
        eE'.symm (twoIsogenyHom h2Ω hbΩ hdΩ (eE (eE.symm (Point.some x y hns)))) := rfl
    rw [hφ_eq, eE.apply_symm_apply, eE'.apply_symm_apply]
    rfl
  have hw_ne : w ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hw
    exact ((map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr u.ne_zero) hw.symm
  have hτw_pm : ∀ (w' : Ω) (hw'_ne : w' ≠ 0) (τ : Ω →ₐ[L] Ω),
      (τ w') ^ 2 = w' ^ 2 → τ w' = w' ∨ τ w' = -w' := by
    intro w' _ τ hsq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hu_mul : (QuotientGroup.mk u : Descent.Classes L) = twoIsogenySelfKummerFun Q₀ :=
    Additive.ofMul.injective hu
  rcases Q₀ with _ | ⟨X, Y, hnsQ⟩
  · -- Case 1: `Q₀ = 0`, `twoIsogenySelfKummerFun 0 = 1`
    change (QuotientGroup.mk u : Descent.Classes L) = 1 at hu_mul
    obtain ⟨s, hs⟩ := (QuotientGroup.eq_one_iff u).mp hu_mul
    change s ^ 2 = u at hs
    have hsΩ_ne : algebraMap L Ω (s : L) ≠ 0 :=
      (map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr s.ne_zero
    let w₀ : Ω := w / algebraMap L Ω (s : L)
    have hw₀_sq : w₀ ^ 2 = 1 := by
      dsimp [w₀]
      rw [div_pow, hw, ← hs, Units.val_pow_eq_pow_val, map_pow, div_self (pow_ne_zero 2 hsΩ_ne)]
    refine ⟨0, ?_, fun τ ↦ ?_⟩
    · change baseChangedTwoIsogenyHom hb hdisc 0 = liftCodomainPointToAlgClosure L Ω a b 0
      unfold liftCodomainPointToAlgClosure
      rw [map_zero, map_zero, map_zero]
    · have hτw : τ w = w := by
        have hw₀_pm : w₀ = 1 ∨ w₀ = -1 := sq_eq_one_iff.mp hw₀_sq
        have hτw₀ : τ w₀ = w₀ := by
          rcases hw₀_pm with hw1 | hw1 <;> rw [hw1] <;> simp
        have hrel : w = w₀ * algebraMap L Ω (s : L) := div_mul_cancel₀ w hsΩ_ne |>.symm
        calc τ w = τ w₀ * τ (algebraMap L Ω (s : L)) := by rw [hrel, map_mul]
          _ = w₀ * algebraMap L Ω (s : L) := by rw [hτw₀, AlgHom.commutes]
          _ = w := hrel.symm
      rw [ite_eq_left hτw, map_zero, sub_self]
  · -- `Q₀ = Point.some X Y hnsQ`
    have hdL' : (-2 * algebraMap F L a) ^ 2 - 4 * ((algebraMap F L a) ^ 2 - 4 * algebraMap F L b) ≠ 0 :=
      twoIsogenyDualDisc_ne_zero h2L hbL
    have heqQ_L := (twoIsogenyCurve_nonsingular_iff h2L hdL hdL' X Y).mp hnsQ
    let XΩ := algebraMap L Ω X
    let YΩ := algebraMap L Ω Y
    have heqQ_Ω : YΩ ^ 2 = XΩ ^ 3 + (-2 * aΩ) * XΩ ^ 2 + (aΩ ^ 2 - 4 * bΩ) * XΩ := by
      have hm := congrArg (algebraMap L Ω) heqQ_L
      simp only [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat, haLΩ, hbLΩ] at hm
      exact hm
    have hlift_eq : ∃ hns_lift,
        eE' (liftCodomainPointToAlgClosure L Ω a b (Point.some X Y hnsQ)) =
          Point.some XΩ YΩ hns_lift := by
      unfold liftCodomainPointToAlgClosure
      have hEqL : ((twoIsogenyCodomain F a b).baseChange L).toAffine =
          (twoIsogenyCodomain L (algebraMap F L a) (algebraMap F L b)).toAffine :=
        congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := L) a b)
      have hns₁ : ((twoIsogenyCodomain F a b).toAffine ⁄ L).Nonsingular X Y := by
        change ((twoIsogenyCodomain F a b).baseChange L).toAffine.Nonsingular X Y
        rwa [hEqL]
      have h₁ : (affineCurveEqPointEquiv hEqL).symm (Point.some X Y hnsQ) =
          (Point.some X Y hns₁ : ((twoIsogenyCodomain F a b).toAffine ⁄ L).Point) := by
        apply (affineCurveEqPointEquiv hEqL).injective
        rw [(affineCurveEqPointEquiv hEqL).apply_symm_apply]
        obtain ⟨_, hc⟩ := affineCurveEqPointEquiv_some_coords hEqL hns₁
        exact hc.symm
      rw [h₁, Point.map_some]
      have hX_map : IsScalarTower.toAlgHom F L Ω X = XΩ := rfl
      have hY_map : IsScalarTower.toAlgHom F L Ω Y = YΩ := rfl
      simp only [hX_map, hY_map]
      exact affineCurveEqPointEquiv_some_coords
        (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := Ω) a b)) _
    obtain ⟨hns_lift, hlift⟩ := hlift_eq
    by_cases hX : X = 0
    · -- Case 2: `X = 0` (`Y = 0`), `twoIsogenySelfKummerFun Q₀ = classOf (a_L^2 - 4 b_L)`
      have hY0 : Y = 0 := by
        rw [hX] at heqQ_L
        have hy2 : Y ^ 2 = 0 := by linear_combination heqQ_L
        exact sq_eq_zero_iff.mp hy2
      have hXΩ0 : XΩ = 0 := by simp [XΩ, hX]
      have hYΩ0 : YΩ = 0 := by simp [YΩ, hY0]
      dsimp [twoIsogenySelfKummerFun] at hu_mul
      rw [ite_eq_left hX] at hu_mul
      have hmk_d : Descent.classOf ((algebraMap F L a) ^ 2 - 4 * algebraMap F L b) =
          QuotientGroup.mk (Units.mk0 _ hdL) := by
        simp [Descent.classOf, hdL]
      rw [hmk_d, QuotientGroup.eq] at hu_mul
      obtain ⟨s, hs⟩ := hu_mul
      have hu_rel : u = Units.mk0 ((algebraMap F L a) ^ 2 - 4 * algebraMap F L b) hdL * (s⁻¹) ^ 2 := by
        change s ^ 2 = u⁻¹ * Units.mk0 _ hdL at hs
        have h1 : u * s ^ 2 = Units.mk0 _ hdL := by rw [hs, mul_inv_cancel_left]
        rw [← h1]; group
      have hsΩ_ne : algebraMap L Ω ((s⁻¹ : Lˣ) : L) ≠ 0 :=
        (map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr (s⁻¹ : Lˣ).ne_zero
      let w₀ : Ω := w / algebraMap L Ω ((s⁻¹ : Lˣ) : L)
      have hw_rel : w = w₀ * algebraMap L Ω ((s⁻¹ : Lˣ) : L) :=
        (div_mul_cancel₀ w hsΩ_ne).symm
      have hw₀_sq : w₀ ^ 2 = aΩ ^ 2 - 4 * bΩ := by
        dsimp [w₀]
        rw [div_pow, hw, hu_rel, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
          Units.val_mk0, mul_div_cancel_right₀ _ (pow_ne_zero 2 hsΩ_ne)]
        simp [map_sub, map_pow, map_mul, map_ofNat, haLΩ, hbLΩ]
      clear_value w₀
      have hw₀_ne : w₀ ≠ 0 := by
        rintro h0
        rw [h0, zero_pow two_ne_zero] at hw₀_sq
        exact hdΩ hw₀_sq.symm
      let x₀ : Ω := (-aΩ + w₀) / 2
      have hx₀_ne : x₀ ≠ 0 := by
        intro hx0
        have hw₀_eq : w₀ = aΩ := by
          have h2x : (-aΩ + w₀) = 0 := (div_eq_zero_iff.mp hx0).resolve_right h2Ω
          linear_combination h2x
        have h4b0 : 4 * bΩ = 0 := by
          have hsq := hw₀_sq
          rw [hw₀_eq] at hsq
          linear_combination hsq
        have h4Ω : (4 : Ω) ≠ 0 := by
          have : (4 : Ω) = 2 ^ 2 := by norm_num
          rw [this]; exact pow_ne_zero 2 h2Ω
        exact mul_ne_zero h4Ω hbΩ h4b0
      have hx₀_quad : x₀ ^ 2 + aΩ * x₀ + bΩ = 0 := by
        dsimp [x₀]
        field_simp [h2Ω]
        linear_combination hw₀_sq
      have hns_P₀ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Nonsingular x₀ 0 := by
        rw [twoIsogenyCurve_nonsingular_iff h2Ω hbΩ hdΩ]
        linear_combination -x₀ * hx₀_quad
      refine ⟨eE.symm (Point.some x₀ 0 hns_P₀), ?_, fun τ ↦ ?_⟩
      · apply eE'.injective
        rw [hlift, hφ_symm x₀ 0 hns_P₀,
          twoIsogenyFun_some_of_ne_zero h2Ω hbΩ hdΩ hns_P₀ hx₀_ne,
          Point.some.injEq, hXΩ0, hYΩ0]
        refine ⟨?_, ?_⟩
        · dsimp [twoIsogenyX]
          field_simp [hx₀_ne]
          linear_combination hx₀_quad
        · simp [twoIsogenyY]
      · obtain ⟨hnsτ, hmapτ⟩ := hmap_symm x₀ 0 hns_P₀ τ
        rw [hmapτ]
        have hτ_iff : τ w = w ↔ τ w₀ = w₀ := by
          have hτrel : τ w = τ w₀ * algebraMap L Ω ((s⁻¹ : Lˣ) : L) := by
            rw [hw_rel, map_mul, AlgHom.commutes]
          rw [hτrel]
          conv_lhs => rw [hw_rel]
          exact ⟨fun h ↦ mul_right_cancel₀ hsΩ_ne h, fun h ↦ congrArg (· * _) h⟩
        have hτa : τ aΩ = aΩ := by rw [← haLΩ]; exact AlgHom.commutes τ _
        have hτw₀_sq : (τ w₀) ^ 2 = w₀ ^ 2 := by
          rw [← map_pow, hw₀_sq, map_sub, map_pow, map_mul, map_ofNat, hτa]
          have hτb : τ bΩ = bΩ := by rw [← hbLΩ]; exact AlgHom.commutes τ _
          rw [hτb]
        by_cases htw : τ w = w
        · rw [ite_eq_left htw]
          have htw₀ : τ w₀ = w₀ := hτ_iff.mp htw
          have hτx₀ : τ x₀ = x₀ := by
            dsimp [x₀]
            rw [map_div₀, map_add, map_neg, map_ofNat, hτa, htw₀]
          have hpt_eq : (Point.some (τ x₀) (τ 0) hnsτ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Point) =
              Point.some x₀ 0 hns_P₀ := by
            rw [Point.some.injEq]
            exact ⟨hτx₀, map_zero τ⟩
          rw [hpt_eq, sub_self]
        · rw [ite_eq_right htw]
          have hntw₀ : τ w₀ ≠ w₀ := fun h ↦ htw (hτ_iff.mpr h)
          have htw₀_neg : τ w₀ = -w₀ :=
            (hτw_pm w₀ hw₀_ne τ hτw₀_sq).resolve_left hntw₀
          have hτx₀ : τ x₀ = bΩ / x₀ := by
            have hprod : x₀ * τ x₀ = bΩ := by
              dsimp [x₀]
              rw [map_div₀, map_add, map_neg, map_ofNat, hτa, htw₀_neg]
              field_simp [h2Ω]
              linear_combination -hw₀_sq
            exact eq_div_of_mul_eq hx₀_ne (mul_comm (τ x₀) x₀ ▸ hprod)
          obtain ⟨hns_add, hadd_orig⟩ :=
            twoIsogenyCurve_add_origin_coords_pub h2Ω hbΩ hdΩ hns_P₀ hx₀_ne
          have hpt_eq : (Point.some (τ x₀) (τ 0) hnsτ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Point) =
              Point.some x₀ 0 hns_P₀ + twoIsogenyOrigin h2Ω hbΩ hdΩ := by
            rw [hadd_orig, Point.some.injEq, hτx₀, map_zero]
            exact ⟨rfl, by ring⟩
          rw [hpt_eq, map_add, add_sub_cancel_left,
            baseChangedTwoIsogenyOrigin_eq_symm_origin Ω hb hdisc]
    · -- Case 3: `X ≠ 0`, `twoIsogenySelfKummerFun Q₀ = classOf X`
      dsimp [twoIsogenySelfKummerFun] at hu_mul
      rw [ite_eq_right hX] at hu_mul
      have hmk_X : Descent.classOf X = QuotientGroup.mk (Units.mk0 X hX) := by
        simp [Descent.classOf, hX]
      rw [hmk_X, QuotientGroup.eq] at hu_mul
      obtain ⟨s, hs⟩ := hu_mul
      have hu_rel : u = Units.mk0 X hX * (s⁻¹) ^ 2 := by
        change s ^ 2 = u⁻¹ * Units.mk0 X hX at hs
        have h1 : u * s ^ 2 = Units.mk0 X hX := by rw [hs, mul_inv_cancel_left]
        rw [← h1]; group
      have hsΩ_ne : algebraMap L Ω ((s⁻¹ : Lˣ) : L) ≠ 0 :=
        (map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr (s⁻¹ : Lˣ).ne_zero
      let w₀ : Ω := w / algebraMap L Ω ((s⁻¹ : Lˣ) : L)
      have hw_rel : w = w₀ * algebraMap L Ω ((s⁻¹ : Lˣ) : L) :=
        (div_mul_cancel₀ w hsΩ_ne).symm
      have hw₀_sq : w₀ ^ 2 = XΩ := by
        dsimp [w₀]
        rw [div_pow, hw, hu_rel, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
          Units.val_mk0, mul_div_cancel_right₀ _ (pow_ne_zero 2 hsΩ_ne)]
      clear_value w₀
      have hXΩ_ne : XΩ ≠ 0 :=
        (map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr hX
      have hw₀_ne : w₀ ≠ 0 := by
        rintro h0
        rw [h0, zero_pow two_ne_zero] at hw₀_sq
        exact hXΩ_ne hw₀_sq.symm
      have hYw_sq : (YΩ / w₀) ^ 2 = (w₀ ^ 2 - aΩ) ^ 2 - 4 * bΩ := by
        rw [div_pow, heqQ_Ω, ← hw₀_sq]
        field_simp [hw₀_ne]
        ring
      let x₀ : Ω := (w₀ ^ 2 - aΩ + YΩ / w₀) / 2
      let x₀' : Ω := (w₀ ^ 2 - aΩ - YΩ / w₀) / 2
      let y₀ : Ω := w₀ * x₀
      have hxx' : x₀ * x₀' = bΩ := by
        have h4 : (4 : Ω) ≠ 0 := by
          have : (4 : Ω) = 2 ^ 2 := by norm_num
          rw [this]; exact pow_ne_zero 2 h2Ω
        have hnum : (w₀ ^ 2 - aΩ + YΩ / w₀) * (w₀ ^ 2 - aΩ - YΩ / w₀) = 4 * bΩ := by
          linear_combination -hYw_sq
        dsimp [x₀, x₀']
        calc ((w₀ ^ 2 - aΩ + YΩ / w₀) / 2) * ((w₀ ^ 2 - aΩ - YΩ / w₀) / 2)
            = ((w₀ ^ 2 - aΩ + YΩ / w₀) * (w₀ ^ 2 - aΩ - YΩ / w₀)) / 4 := by
                field_simp [h2Ω, h4]; ring
          _ = (4 * bΩ) / 4 := by rw [hnum]
          _ = bΩ := mul_div_cancel_left₀ bΩ h4
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hbΩ (by rw [h0, zero_mul] at hxx'; exact hxx'.symm)
      have hx₀'_eq : x₀' = bΩ / x₀ :=
        eq_div_of_mul_eq hx₀_ne (mul_comm x₀' x₀ ▸ hxx')
      have hx_sum : x₀ + aΩ + bΩ / x₀ = XΩ := by
        rw [← hx₀'_eq]
        dsimp [x₀, x₀']
        calc (w₀ ^ 2 - aΩ + YΩ / w₀) / 2 + aΩ + (w₀ ^ 2 - aΩ - YΩ / w₀) / 2
            = (2 * w₀ ^ 2) / 2 := by field_simp [h2Ω]; ring
          _ = w₀ ^ 2 := mul_div_cancel_left₀ _ h2Ω
          _ = XΩ := hw₀_sq
      have hns_P₀ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Nonsingular x₀ y₀ := by
        rw [twoIsogenyCurve_nonsingular_iff h2Ω hbΩ hdΩ]
        have h1 : x₀ ^ 3 + aΩ * x₀ ^ 2 + bΩ * x₀ = x₀ ^ 2 * (x₀ + aΩ + bΩ / x₀) := by
          field_simp [hx₀_ne]
        rw [h1, hx_sum, ← hw₀_sq]
        dsimp [y₀]; ring
      refine ⟨eE.symm (Point.some x₀ y₀ hns_P₀), ?_, fun τ ↦ ?_⟩
      · apply eE'.injective
        rw [hlift, hφ_symm x₀ y₀ hns_P₀,
          twoIsogenyFun_some_of_ne_zero h2Ω hbΩ hdΩ hns_P₀ hx₀_ne,
          Point.some.injEq]
        refine ⟨hx_sum, ?_⟩
        dsimp [twoIsogenyY, y₀]
        have hdiff : x₀ - bΩ / x₀ = YΩ / w₀ := by
          rw [← hx₀'_eq]
          dsimp [x₀, x₀']
          calc (w₀ ^ 2 - aΩ + YΩ / w₀) / 2 - (w₀ ^ 2 - aΩ - YΩ / w₀) / 2
              = (2 * (YΩ / w₀)) / 2 := by ring
            _ = YΩ / w₀ := mul_div_cancel_left₀ _ h2Ω
        calc w₀ * x₀ * (1 - bΩ / x₀ ^ 2)
            = w₀ * (x₀ - bΩ / x₀) := by field_simp [hx₀_ne]
          _ = w₀ * (YΩ / w₀) := by rw [hdiff]
          _ = YΩ := mul_div_cancel₀ YΩ hw₀_ne
      · obtain ⟨hnsτ, hmapτ⟩ := hmap_symm x₀ y₀ hns_P₀ τ
        rw [hmapτ]
        have hτ_iff : τ w = w ↔ τ w₀ = w₀ := by
          have hτrel : τ w = τ w₀ * algebraMap L Ω ((s⁻¹ : Lˣ) : L) := by
            rw [hw_rel, map_mul, AlgHom.commutes]
          rw [hτrel]
          conv_lhs => rw [hw_rel]
          exact ⟨fun h ↦ mul_right_cancel₀ hsΩ_ne h, fun h ↦ congrArg (· * _) h⟩
        have hτa : τ aΩ = aΩ := by rw [← haLΩ]; exact AlgHom.commutes τ _
        have hτX : τ XΩ = XΩ := AlgHom.commutes τ X
        have hτY : τ YΩ = YΩ := AlgHom.commutes τ Y
        have hτw₀_sq : (τ w₀) ^ 2 = w₀ ^ 2 := by
          rw [← map_pow, hw₀_sq, hτX]
        by_cases htw : τ w = w
        · rw [ite_eq_left htw]
          have htw₀ : τ w₀ = w₀ := hτ_iff.mp htw
          have hτx₀ : τ x₀ = x₀ := by
            dsimp [x₀]
            rw [map_div₀, map_add, map_sub, map_pow, map_div₀, map_ofNat, hτa, hτY, htw₀]
          have hτy₀ : τ y₀ = y₀ := by
            dsimp [y₀]; rw [map_mul, htw₀, hτx₀]
          have hpt_eq : (Point.some (τ x₀) (τ y₀) hnsτ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Point) =
              Point.some x₀ y₀ hns_P₀ := by
            rw [Point.some.injEq]
            exact ⟨hτx₀, hτy₀⟩
          rw [hpt_eq, sub_self]
        · rw [ite_eq_right htw]
          have hntw₀ : τ w₀ ≠ w₀ := fun h ↦ htw (hτ_iff.mpr h)
          have htw₀_neg : τ w₀ = -w₀ :=
            (hτw_pm w₀ hw₀_ne τ hτw₀_sq).resolve_left hntw₀
          have hτx₀ : τ x₀ = bΩ / x₀ := by
            rw [← hx₀'_eq]
            dsimp [x₀, x₀']
            rw [map_div₀, map_add, map_sub, map_pow, map_div₀, map_ofNat, hτa, hτY, htw₀_neg,
              div_neg, neg_sq]
            ring
          have hτy₀ : τ y₀ = -y₀ * bΩ / x₀ ^ 2 := by
            dsimp [y₀]
            rw [map_mul, htw₀_neg, hτx₀]
            field_simp [hx₀_ne]
          obtain ⟨hns_add, hadd_orig⟩ :=
            twoIsogenyCurve_add_origin_coords_pub h2Ω hbΩ hdΩ hns_P₀ hx₀_ne
          have hpt_eq : (Point.some (τ x₀) (τ y₀) hnsτ : (twoIsogenyCurve Ω aΩ bΩ).toAffine.Point) =
              Point.some x₀ y₀ hns_P₀ + twoIsogenyOrigin h2Ω hbΩ hdΩ := by
            rw [hadd_orig, Point.some.injEq, hτx₀, hτy₀]
            exact ⟨rfl, rfl⟩
          rw [hpt_eq, map_add, add_sub_cancel_left,
            baseChangedTwoIsogenyOrigin_eq_symm_origin Ω hb hdisc]

/-- Surjectivity of `baseChangedTwoIsogenyHom` over any algebraically closed `F`-algebra `Ω`. -/
theorem baseChangedTwoIsogenyHom_surjective
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (baseChangedTwoIsogenyHom (Ω := Ω) hb hdisc) := by
  intro Q
  let eE' := affineCurveEqPointEquiv
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := Ω) a b))
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap F Ω) 2]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  have hbΩ : algebraMap F Ω b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
  have hdΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
    have hm : algebraMap F Ω (a ^ 2 - 4 * b) =
        (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  have _ : CharZero Ω := charZero_of_injective_algebraMap (RingHom.injective (algebraMap F Ω))
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (twoIsogenyKummerHom h2Ω hbΩ hdΩ (eE' Q)))
  obtain ⟨w, hw_mul⟩ := IsAlgClosed.isSquare (u : Ω)
  have hw : w ^ 2 = algebraMap Ω Ω (u : Ω) := by rw [sq, ← hw_mul]; rfl
  obtain ⟨P, hP, _⟩ := exists_preimage_and_twist_of_kummerRep (L := Ω) (Ω := Ω) hb hdisc
    (eE' Q) u (Additive.toMul.injective hu) w hw
  refine ⟨P, ?_⟩
  rw [hP]
  unfold liftCodomainPointToAlgClosure
  have hid : IsScalarTower.toAlgHom F Ω Ω = AlgHom.id F Ω := AlgHom.ext fun _ ↦ rfl
  rw [hid]
  have hmap_id : ∀ R : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point,
      Point.map (W' := (twoIsogenyCodomain F a b).toAffine) (AlgHom.id F Ω) R = R := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · rw [Point.map_some]; rfl
  rw [hmap_id, eE'.symm_apply_apply]

/-- **Universal Galois Twist Descent Characterization of Local & Global `2`-Isogeny Kummer Images**:
Given any Galois action `algL : G → (Ω →ₐ[L] Ω)` with fixed subfield `L` (`hfixed`), a class
`[u] ∈ Additive (Descent.Classes L)` (with `w ^ 2 = algebraMap L Ω u`) lies in `Set.range δ_{φ, L}`
**if and only if** the `E[φ]`-valued twist `g ↦ if algL g w = w then 0 else (0, 0)` is a
`1`-coboundary `g • P - P` in `E(Ω)`. -/
private theorem mem_kummerRange_iff_exists_point_coboundary
    {F L Ω G : Type*} [Field F] [CharZero F] [Field L] [CharZero L] [DecidableEq L]
    [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hbL : algebraMap F L b ≠ 0)
    (hdL : (algebraMap F L a) ^ 2 - 4 * algebraMap F L b ≠ 0)
    (algL : G → (Ω →ₐ[L] Ω))
    (hfixed : ∀ x : Ω, (∀ g : G, algL g x = x) → x ∈ Set.range (algebraMap L Ω))
    (u : Lˣ) (w : Ω) (hw : w ^ 2 = algebraMap L Ω (u : L)) :
    Additive.ofMul (QuotientGroup.mk u) ∈
      Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : L) ≠ 0) hbL hdL) ↔
    ∃ P : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point,
      ∀ g : G,
        Point.map (W' := (twoIsogenyCurve F a b).toAffine) ((algL g).restrictScalars F) P - P =
          if algL g w = w then 0 else baseChangedTwoIsogenyOrigin Ω hb hdisc := by
  constructor
  · rintro ⟨Q₀, hQ₀⟩
    obtain ⟨P, _, hP_tw⟩ := exists_preimage_and_twist_of_kummerRep hb hdisc Q₀ u hQ₀.symm w hw
    exact ⟨P, fun g ↦ hP_tw (algL g)⟩
  · rintro ⟨P, hP⟩
    have h2Ω : (2 : Ω) ≠ 0 := by
      rw [← map_ofNat (algebraMap F Ω) 2]
      exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
    have horig_ker : baseChangedTwoIsogenyHom (Ω := Ω) hb hdisc
        (baseChangedTwoIsogenyOrigin Ω hb hdisc) = 0 :=
      (ker_baseChangedTwoIsogenyHom_iff hb hdisc _).mpr (Or.inr rfl)
    -- `Q_Ω := φ(P)` is fixed by all `g : G`
    let QΩ := baseChangedTwoIsogenyHom (Ω := Ω) hb hdisc P
    have hQΩ_fix : ∀ g : G,
        Point.map (W' := (twoIsogenyCodomain F a b).toAffine)
          ((algL g).restrictScalars F) QΩ = QΩ := by
      intro g
      have hcomm := (baseChangedTwoIsogenyHom_comm_map hb hdisc
        ((algL g).restrictScalars F) P).symm
      rw [hcomm, ← sub_eq_zero, ← map_sub, hP g]
      split_ifs
      · exact map_zero _
      · exact horig_ker
    -- Descend `QΩ` to `Q₀ : (twoIsogenyCodomain L a_L b_L).toAffine.Point`
    let eL := affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq (Ω := L) a b))
    have hex_Q₀ : ∃ Q₀ : (twoIsogenyCodomain L (algebraMap F L a) (algebraMap F L b)).toAffine.Point,
        liftCodomainPointToAlgClosure L Ω a b Q₀ = QΩ := by
      rcases hQ : QΩ with _ | ⟨X, Y, hns⟩
      · refine ⟨0, ?_⟩
        change liftCodomainPointToAlgClosure L Ω a b 0 = 0
        unfold liftCodomainPointToAlgClosure
        rw [map_zero, map_zero]
      · have hXY_fix : ∀ g : G, algL g X = X ∧ algL g Y = Y := by
          intro g
          have hg := hQΩ_fix g
          rw [hQ, Point.map_some, Point.some.injEq] at hg
          exact hg
        obtain ⟨X₀, hX₀⟩ := hfixed X fun g ↦ (hXY_fix g).1
        obtain ⟨Y₀, hY₀⟩ := hfixed Y fun g ↦ (hXY_fix g).2
        let uAlg : L →ₐ[F] Ω := IsScalarTower.toAlgHom F L Ω
        have hnsL : ((twoIsogenyCodomain F a b).toAffine ⁄ L).Nonsingular X₀ Y₀ := by
          apply ((twoIsogenyCodomain F a b).toAffine.baseChange_nonsingular uAlg.injective X₀ Y₀).1
          change ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Nonsingular
            (algebraMap L Ω X₀) (algebraMap L Ω Y₀)
          simpa only [hX₀, hY₀] using hns
        refine ⟨eL (Point.some X₀ Y₀ hnsL), ?_⟩
        unfold liftCodomainPointToAlgClosure
        rw [eL.symm_apply_apply, Point.map_some]
        simp only [Point.some.injEq]
        exact ⟨hX₀, hY₀⟩
    obtain ⟨Q₀, hQ₀_lift⟩ := hex_Q₀
    obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk_surjective
      (Additive.toMul (twoIsogenyKummerHom (two_ne_zero : (2 : L) ≠ 0) hbL hdL Q₀))
    obtain ⟨w₀, hw₀_mul⟩ := IsAlgClosed.isSquare (algebraMap L Ω (u₀ : L))
    have hw₀ : w₀ ^ 2 = algebraMap L Ω (u₀ : L) := by rw [sq, ← hw₀_mul]
    obtain ⟨P₀, hP₀_φ, hP₀_tw⟩ := exists_preimage_and_twist_of_kummerRep hb hdisc Q₀ u₀
      (Additive.toMul.injective hu₀) w₀ hw₀
    have hdiff_ker : P - P₀ = 0 ∨ P - P₀ = baseChangedTwoIsogenyOrigin Ω hb hdisc := by
      rw [← ker_baseChangedTwoIsogenyHom_iff hb hdisc (P - P₀), map_sub, hP₀_φ, hQ₀_lift]
      exact sub_self QΩ
    have hdiff_fix : ∀ g : G,
        Point.map (W' := (twoIsogenyCurve F a b).toAffine)
          ((algL g).restrictScalars F) (P - P₀) = P - P₀ := by
      intro g
      rcases hdiff_ker with h0 | hT
      · rw [h0, map_zero]
      · rw [hT, map_baseChangedTwoIsogenyOrigin]
    have htw_eq : ∀ g : G, algL g w = w ↔ algL g w₀ = w₀ := by
      intro g
      have heq_tw :
          Point.map (W' := (twoIsogenyCurve F a b).toAffine) ((algL g).restrictScalars F) P - P =
            Point.map (W' := (twoIsogenyCurve F a b).toAffine)
              ((algL g).restrictScalars F) P₀ - P₀ := by
        have h1 := hdiff_fix g
        rw [map_sub] at h1
        let gP := Point.map (W' := (twoIsogenyCurve F a b).toAffine)
          ((algL g).restrictScalars F) P
        let gP₀ := Point.map (W' := (twoIsogenyCurve F a b).toAffine)
          ((algL g).restrictScalars F) P₀
        change gP - gP₀ = P - P₀ at h1
        calc gP - P = (gP - gP₀) - (P - P₀) + (gP₀ - P₀) := by abel
          _ = 0 + (gP₀ - P₀) := by rw [h1, sub_self]
          _ = gP₀ - P₀ := zero_add _
      rw [hP g, hP₀_tw (algL g)] at heq_tw
      have hT_ne := baseChangedTwoIsogenyOrigin_ne_zero Ω hb hdisc
      by_cases h1 : algL g w = w <;> by_cases h2 : algL g w₀ = w₀
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · rw [ite_eq_left h1, ite_eq_right h2] at heq_tw
        exact (hT_ne heq_tw.symm).elim
      · rw [ite_eq_right h1, ite_eq_left h2] at heq_tw
        exact (hT_ne heq_tw).elim
      · exact ⟨fun h ↦ (h1 h).elim, fun _ ↦ by contradiction⟩
    have hw_ne : w ≠ 0 := by
      rintro rfl; rw [zero_pow two_ne_zero] at hw
      exact ((map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr u.ne_zero) hw.symm
    have hw₀_ne : w₀ ≠ 0 := by
      rintro rfl; rw [zero_pow two_ne_zero] at hw₀
      exact ((map_ne_zero_iff (algebraMap L Ω) (RingHom.injective _)).mpr u₀.ne_zero) hw₀.symm
    have hratio_fix : ∀ g : G, algL g (w / w₀) = w / w₀ := by
      intro g
      have hgw_sq : (algL g w) ^ 2 = w ^ 2 := by
        rw [← map_pow, hw, AlgHom.commutes]
      have hgw₀_sq : (algL g w₀) ^ 2 = w₀ ^ 2 := by
        rw [← map_pow, hw₀, AlgHom.commutes]
      rw [map_div₀]
      by_cases h1 : algL g w = w
      · rw [h1, (htw_eq g).mp h1]
      · have h2 : algL g w₀ ≠ w₀ := fun h ↦ h1 ((htw_eq g).mpr h)
        have hneg1 : algL g w = -w := (sq_eq_sq_iff_eq_or_eq_neg.mp hgw_sq).resolve_left h1
        have hneg2 : algL g w₀ = -w₀ := (sq_eq_sq_iff_eq_or_eq_neg.mp hgw₀_sq).resolve_left h2
        rw [hneg1, hneg2, neg_div_neg_eq]
    obtain ⟨s, hs⟩ := hfixed (w / w₀) hratio_fix
    have hs_ne : s ≠ 0 := by
      rintro rfl
      rw [map_zero] at hs
      exact div_ne_zero hw_ne hw₀_ne hs.symm
    have hsq_eq : u = u₀ * (Units.mk0 s hs_ne) ^ 2 := by
      apply Units.ext
      apply (RingHom.injective (algebraMap L Ω))
      calc algebraMap L Ω (u : L)
          = w ^ 2 := hw.symm
        _ = w₀ ^ 2 * (w / w₀) ^ 2 := by field_simp [hw₀_ne]
        _ = algebraMap L Ω ((u₀ * (Units.mk0 s hs_ne) ^ 2 : Lˣ) : L) := by
              rw [← hs, hw₀, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
                map_mul, map_pow]
    refine ⟨Q₀, ?_⟩
    rw [← Additive.toMul.injective hu₀]
    apply congrArg Additive.ofMul
    refine (QuotientGroup.eq (s := Descent.squares L)).mpr ⟨Units.mk0 s hs_ne, ?_⟩
    change (Units.mk0 s hs_ne) ^ 2 = u₀⁻¹ * u
    rw [hsq_eq]
    group
attribute [local instance] qbAlg

/-- Locally constant property of any `GalChar F` (`GK F → qbar`) since `χ.ker` is open. -/
private theorem isLocallyConstant_galChar
    {F : IntermediateField ℚ ℂ} [NumberField F] (χ : GalChar F) :
    IsLocallyConstant (χ : GK F → qbar) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  have hnhds1 : (χ.ker : Set (GK F)) ∈ nhds ((fun g : GK F ↦ g₀⁻¹ * g) g₀) := by
    dsimp
    rw [inv_mul_cancel]
    exact χ.isOpen_ker.mem_nhds χ.ker.one_mem
  have hcont : Continuous (fun g : GK F ↦ g₀⁻¹ * g) :=
    continuous_const.mul continuous_id
  have hnhds_g₀ : (fun g : GK F ↦ g₀⁻¹ * g) ⁻¹' (χ.ker : Set (GK F)) ∈ nhds g₀ :=
    hcont.continuousAt hnhds1
  filter_upwards [hnhds_g₀] with g hg
  change χ (g₀⁻¹ * g) = 1 at hg
  have hmul : χ g₀ * χ (g₀⁻¹ * g) = χ g := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hg, mul_one] at hmul
  exact hmul.symm

/-- Every character `χ : GalChar F` with `χ ^ 2 = 1` takes only values `1` or `-1` in `qbar`. -/
private theorem galChar_eq_one_or_neg_one_of_sq_eq_one
    {F : IntermediateField ℚ ℂ} [NumberField F] (χ : GalChar F) (hχ : χ ^ 2 = 1) (g : GK F) :
    χ g = 1 ∨ χ g = -1 := by
  have hsq : (χ g) ^ 2 = 1 := by
    rw [← CFT.Char.pow_apply, hχ, CFT.Char.one_apply]
  exact sq_eq_one_iff.mp hsq

/-- Order-`2` point `1`-cocycle `g ↦ if χ g = 1 then 0 else (0, 0)` on `pointRep (twoIsogenyCurve F a b)`
associated to any character `χ : GalChar F` with `χ ^ 2 = 1`. -/
def galCharPointCocycle
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (χ : GalChar F) (hχ : χ ^ 2 = 1) :
    groupCohomology.cocycles₁ (pointRep (twoIsogenyCurve F a b)) :=
  let T : pointRep (twoIsogenyCurve F a b) := baseChangedTwoIsogenyOrigin qbar hb hdisc
  ⟨fun g : GK F ↦ if χ g = 1 then (0 : pointRep (twoIsogenyCurve F a b)) else T, by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g₁ g₂
    have hact_T : (pointRep (twoIsogenyCurve F a b)).ρ g₁ T = T :=
      map_baseChangedTwoIsogenyOrigin hb hdisc (GKEquiv F g₁).toAlgHom
    have hT2 : T + T = 0 := baseChangedTwoIsogenyOrigin_add_self qbar hb hdisc
    have hneg1_ne : (-1 : qbar) ≠ 1 := by norm_num
    have hprod : (-1 : qbar) * (-1 : qbar) = 1 := by norm_num
    rw [map_mul]
    rcases galChar_eq_one_or_neg_one_of_sq_eq_one χ hχ g₁ with h1 | h1 <;>
      rcases galChar_eq_one_or_neg_one_of_sq_eq_one χ hχ g₂ with h2 | h2
    · rw [h1, h2, mul_one, ite_eq_left rfl, map_zero, add_zero]
    · rw [h1, h2, one_mul, ite_eq_right hneg1_ne, ite_eq_left rfl, hact_T, add_zero]
    · rw [h1, h2, mul_one, ite_eq_right hneg1_ne, ite_eq_left rfl, map_zero, zero_add]
    · rw [h1, h2, hprod, ite_eq_left rfl, ite_eq_right hneg1_ne, hact_T, hT2]⟩

theorem galCharPointCocycle_apply_point
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (χ : GalChar F) (hχ : χ ^ 2 = 1) (g : GK F) :
    (galCharPointCocycle F hb hdisc χ hχ :
        GK F → ((twoIsogenyCurve F a b).toAffine ⁄ qbar).Point) g =
      if χ g = 1 then (0 : ((twoIsogenyCurve F a b).toAffine ⁄ qbar).Point)
      else baseChangedTwoIsogenyOrigin qbar hb hdisc := rfl

theorem galCharPointCocycle_apply_pointRep
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (χ : GalChar F) (hχ : χ ^ 2 = 1) (g : GK F) :
    (galCharPointCocycle F hb hdisc χ hχ :
        GK F → pointRep (twoIsogenyCurve F a b)) g =
      if χ g = 1 then (0 : pointRep (twoIsogenyCurve F a b))
      else (baseChangedTwoIsogenyOrigin qbar hb hdisc : pointRep (twoIsogenyCurve F a b)) := rfl

theorem isLocallyConstant_galCharPointCocycle
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (χ : GalChar F) (hχ : χ ^ 2 = 1) :
    IsLocallyConstant
      (galCharPointCocycle F hb hdisc χ hχ : GK F → pointRep (twoIsogenyCurve F a b)) :=
  (isLocallyConstant_galChar χ).comp
    (fun z : qbar ↦ if z = 1 then (0 : pointRep (twoIsogenyCurve F a b))
      else (baseChangedTwoIsogenyOrigin qbar hb hdisc : pointRep (twoIsogenyCurve F a b)))

/-- Native `H¹(G_F, E(qbar))` class attached to `t : Fˣ` via `Kummer.symbol hζ₂ t` and `(0, 0) ∈ E[φ]`. -/
def kummerUnitToPointH1
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (t : Fˣ) :
    nativeH1 (pointRep (twoIsogenyCurve F a b)) :=
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  let z := galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t) (Kummer.symbol_pow hζ₂ t)
  (discreteH1Comparison (pointRep (twoIsogenyCurve F a b))
    (locallyConstant_pointOrbit (twoIsogenyCurve F a b))).symm
    ⟨groupCohomology.H1π (pointRep (twoIsogenyCurve F a b)) z,
      (cocycle_locallyConstant_iff_class (pointRep (twoIsogenyCurve F a b))
        (locallyConstant_pointOrbit (twoIsogenyCurve F a b)) z).mpr
        (isLocallyConstant_galCharPointCocycle F hb hdisc _ _)⟩

private theorem kummerUnitToPointH1_mul
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (t₁ t₂ : Fˣ) :
    kummerUnitToPointH1 F hb hdisc (t₁ * t₂) =
      kummerUnitToPointH1 F hb hdisc t₁ + kummerUnitToPointH1 F hb hdisc t₂ := by
  let E := twoIsogenyCurve F a b
  let hLC := locallyConstant_pointOrbit E
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  apply (discreteH1Comparison (pointRep E) hLC).injective
  rw [map_add]
  dsimp [kummerUnitToPointH1]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change groupCohomology.H1π (pointRep E)
      (galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ (t₁ * t₂)) _) =
    groupCohomology.H1π (pointRep E)
      (galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t₁) _) +
    groupCohomology.H1π (pointRep E)
      (galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t₂) _)
  rw [← map_add]
  congr 1
  apply Subtype.ext
  funext g
  let T : pointRep E := baseChangedTwoIsogenyOrigin qbar hb hdisc
  change (if Kummer.symbol hζ₂ (t₁ * t₂) g = 1 then (0 : pointRep E) else T) =
    (if Kummer.symbol hζ₂ t₁ g = 1 then (0 : pointRep E) else T) +
      (if Kummer.symbol hζ₂ t₂ g = 1 then (0 : pointRep E) else T)
  have hmul_g : Kummer.symbol hζ₂ (t₁ * t₂) g =
      Kummer.symbol hζ₂ t₁ g * Kummer.symbol hζ₂ t₂ g := by
    rw [map_mul]; rfl
  rw [hmul_g]
  have hT2 : T + T = 0 := baseChangedTwoIsogenyOrigin_add_self qbar hb hdisc
  have hneg1_ne : (-1 : qbar) ≠ 1 := by norm_num
  have hprod : (-1 : qbar) * (-1 : qbar) = 1 := by norm_num
  rcases galChar_eq_one_or_neg_one_of_sq_eq_one (Kummer.symbol hζ₂ t₁)
      (Kummer.symbol_pow hζ₂ t₁) g with h1 | h1 <;>
    rcases galChar_eq_one_or_neg_one_of_sq_eq_one (Kummer.symbol hζ₂ t₂)
      (Kummer.symbol_pow hζ₂ t₂) g with h2 | h2
  · rw [h1, h2, mul_one, ite_eq_left rfl, add_zero]
  · rw [h1, h2, one_mul, ite_eq_right hneg1_ne, ite_eq_left rfl, zero_add]
  · rw [h1, h2, mul_one, ite_eq_right hneg1_ne, ite_eq_left rfl, add_zero]
  · rw [h1, h2, hprod, ite_eq_left rfl, ite_eq_right hneg1_ne, hT2]

private theorem kummerUnitToPointH1_sq
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (s : Fˣ) :
    kummerUnitToPointH1 F hb hdisc (s ^ 2) = 0 := by
  let E := twoIsogenyCurve F a b
  let hLC := locallyConstant_pointOrbit E
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  apply (discreteH1Comparison (pointRep E) hLC).injective
  rw [map_zero]
  dsimp [kummerUnitToPointH1]
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change groupCohomology.H1π (pointRep E)
    (galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ (s ^ 2)) _) = 0
  have hcoc0 : galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ (s ^ 2))
      (Kummer.symbol_pow hζ₂ (s ^ 2)) = 0 := by
    apply Subtype.ext
    funext g
    have hsym1 : Kummer.symbol hζ₂ (s ^ 2) g = 1 := by
      rw [map_pow, Kummer.symbol_pow]; rfl
    exact ite_eq_left hsym1
  rw [hcoc0, map_zero]

/-- Explicit Kummer-to-`H¹(G_F, E(qbar))` connecting homomorphism
`Additive (Descent.Classes F) →+ nativeH1 (pointRep (twoIsogenyCurve F a b))`. -/
def kummerToPointH1
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Additive (Descent.Classes F) →+ nativeH1 (pointRep (twoIsogenyCurve F a b)) :=
  AddMonoidHom.mk'
    (fun c ↦ Quotient.lift (kummerUnitToPointH1 F hb hdisc)
      (fun u₁ u₂ h ↦ by
        obtain ⟨w, hw⟩ := (QuotientGroup.eq (s := Descent.squares F)).mp (Quotient.sound h)
        have hu₂ : u₂ = u₁ * w ^ 2 := by
          change w ^ 2 = u₁⁻¹ * u₂ at hw
          rw [hw, mul_inv_cancel_left]
        rw [hu₂, kummerUnitToPointH1_mul, kummerUnitToPointH1_sq, add_zero])
      (Additive.toMul c))
    (fun c₁ c₂ ↦ by
      obtain ⟨u₁, h₁⟩ := QuotientGroup.mk_surjective (Additive.toMul c₁)
      obtain ⟨u₂, h₂⟩ := QuotientGroup.mk_surjective (Additive.toMul c₂)
      have hc₁ : c₁ = Additive.ofMul (QuotientGroup.mk u₁) := Additive.toMul.injective h₁.symm
      have hc₂ : c₂ = Additive.ofMul (QuotientGroup.mk u₂) := Additive.toMul.injective h₂.symm
      have hc₁₂ : c₁ + c₂ = Additive.ofMul (QuotientGroup.mk (u₁ * u₂)) := by
        rw [hc₁, hc₂, ← ofMul_mul, QuotientGroup.mk_mul]
      rw [hc₁₂, hc₁, hc₂]
      exact kummerUnitToPointH1_mul F hb hdisc u₁ u₂)

theorem kummerToPointH1_ofMul_mk
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (t : Fˣ) :
    kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)) =
      kummerUnitToPointH1 F hb hdisc t := rfl

/-- **Global Exactness (`ker(kummerToPointH1) = im(δ_{φ, F})`)**:
`kummerToPointH1 F hb hdisc c = 0 ↔ c ∈ Set.range (twoIsogenyKummerHom two_ne_zero hb hdisc)`. -/
theorem kummerToPointH1_eq_zero_iff
    (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (c : Additive (Descent.Classes F)) :
    kummerToPointH1 F hb hdisc c = 0 ↔
      c ∈ Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc) := by
  let E := twoIsogenyCurve F a b
  let hLC := locallyConstant_pointOrbit E
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  have hc_eq : c = Additive.ofMul (QuotientGroup.mk t) := Additive.toMul.injective ht.symm
  rw [hc_eq]
  let z := galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t) (Kummer.symbol_pow hζ₂ t)
  have hz : (discreteH1Comparison (pointRep E) hLC
      (kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)))).val =
      groupCohomology.H1π (pointRep E) z := by
    rw [kummerToPointH1_ofMul_mk]
    dsimp [kummerUnitToPointH1]
    rw [LinearEquiv.apply_symm_apply]
  have hzero_iff : kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)) = 0 ↔
      ∃ P : ((twoIsogenyCurve F a b).toAffine ⁄ qbar).Point,
        ∀ g : GK F,
          (if Kummer.symbol hζ₂ t g = 1 then (0 : ((twoIsogenyCurve F a b).toAffine ⁄ qbar).Point)
            else baseChangedTwoIsogenyOrigin qbar hb hdisc) =
            Point.map (W' := E.toAffine) (GKEquiv F g).toAlgHom P - P := by
    rw [← LinearEquiv.map_eq_zero_iff (discreteH1Comparison (pointRep E) hLC),
      ← Submodule.coe_eq_zero, hz, groupCohomology.H1π_eq_zero_iff]
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨P, fun g ↦ ?_⟩
      have hg : (if Kummer.symbol hζ₂ t g = 1 then (0 : pointRep E)
          else (baseChangedTwoIsogenyOrigin qbar hb hdisc : pointRep E)) =
          (pointRep E).ρ g P - P := (congrFun hP g).symm
      by_cases hs : Kummer.symbol hζ₂ t g = 1
      · exact (ite_eq_left hs).trans ((ite_eq_left hs).symm.trans hg)
      · exact (ite_eq_right hs).trans ((ite_eq_right hs).symm.trans hg)
    · rintro ⟨P, hP⟩
      let P' : pointRep E := P
      refine ⟨P', funext fun g ↦ ?_⟩
      have hg := (hP g).symm
      show (pointRep E).ρ g P' - P' =
        if Kummer.symbol hζ₂ t g = 1 then (0 : pointRep E)
        else (baseChangedTwoIsogenyOrigin qbar hb hdisc : pointRep E)
      by_cases hs : Kummer.symbol hζ₂ t g = 1
      · exact (hg.trans (ite_eq_left hs)).trans (ite_eq_left hs).symm
      · exact (hg.trans (ite_eq_right hs)).trans (ite_eq_right hs).symm
  rw [hzero_iff]
  let w : qbar := Kummer.root 2 t
  have hw : w ^ 2 = algebraMap F qbar (t : F) := by
    have hr := Kummer.root_pow (n := 2) t
    exact hr.trans (Subtype.ext rfl)
  let _ : Algebra.IsAlgebraic F qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let _ : IsGalois F qbar := IsGalois.tower_top_of_isGalois ℚ F qbar
  have hfixed : ∀ x : qbar, (∀ g : GK F, (GKEquiv F g).toAlgHom x = x) →
      x ∈ Set.range (algebraMap F qbar) := by
    intro x hx
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).mpr
      fun τ ↦ hx ((GKEquiv F).symm τ)
  have hbF : algebraMap F F b ≠ 0 := by simpa using hb
  have hdF : (algebraMap F F a) ^ 2 - 4 * algebraMap F F b ≠ 0 := by simpa using hdisc
  have hrw := mem_kummerRange_iff_exists_point_coboundary (F := F) (L := F) (Ω := qbar)
    hb hdisc hbF hdF (fun g : GK F ↦ (GKEquiv F g).toAlgHom) hfixed t w hw
  have hrange_F : Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hbF hdF) =
      Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc) := rfl
  rw [hrange_F] at hrw
  rw [hrw]
  refine exists_congr fun P ↦ forall_congr' fun g ↦ ?_
  have hsym_iff : Kummer.symbol hζ₂ t g = 1 ↔ (GKEquiv F g).toAlgHom w = w := by
    rw [Kummer.symbol_apply, div_eq_one_iff_eq (Kummer.root_ne (n := 2) t)]
    rfl
  have hres : (GKEquiv F g).toAlgHom.restrictScalars F = (GKEquiv F g).toAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  rw [hres]
  by_cases hs : Kummer.symbol hζ₂ t g = 1
  · rw [ite_eq_left hs, ite_eq_left (hsym_iff.mp hs), eq_comm]
  · have hns : (GKEquiv F g).toAlgHom w ≠ w := fun h ↦ hs (hsym_iff.mpr h)
    rw [ite_eq_right hs, ite_eq_right hns, eq_comm]

/-- **All-Place Local Exactness (Including `v ∣ 2`)**:
At **100% of places `v : Place F`**, `placePointH1Map F v E (kummerToPointH1 F hb hdisc c) = 0`
**if and only if** `localClassRestriction v c ∈ localTwoIsogenyKummerSubgroup hb hdisc v`. -/
theorem placePointH1Map_kummerToPointH1_eq_zero_iff
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (v : Place F) (c : Additive (Descent.Classes F)) :
    placePointH1Map F v (twoIsogenyCurve F a b) (kummerToPointH1 F hb hdisc c) = 0 ↔
      localClassRestriction v c ∈ localTwoIsogenyKummerSubgroup hb hdisc v := by
  let E := twoIsogenyCurve F a b
  let hLC := locallyConstant_pointOrbit E
  let hLCv := absPointRep_locallyConstant F v.Completion E
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  have hc_eq : c = Additive.ofMul (QuotientGroup.mk t) := Additive.toMul.injective ht.symm
  rw [hc_eq]
  let z := galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t) (Kummer.symbol_pow hζ₂ t)
  have hz : groupCohomology.H1π (pointRep E) z =
      (discreteH1Comparison (pointRep E) hLC
        (kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)))).val := by
    rw [kummerToPointH1_ofMul_mk]
    dsimp [kummerUnitToPointH1]
    rw [LinearEquiv.apply_symm_apply]
  unfold placePointH1Map
  change _root_.ContinuousCohomology.map (gkPlaceRestriction F v)
      (discreteTopHom (placePointCoeff F v E)) 1
      (kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t))) = 0 ↔ _
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v E) hLC hLCv _ z hz]
  have hlhs_pt :
      (∃ b : absPointRep F v.Completion E,
        ∀ σ : Field.absoluteGaloisGroup v.Completion,
          (placePointCoeff F v E).hom (z (gkPlaceRestriction F v σ)) =
            (absPointRep F v.Completion E).ρ σ b - b) ↔
      (∃ P : (E.toAffine ⁄ (AlgebraicClosure v.Completion)).Point,
        ∀ σ : Field.absoluteGaloisGroup v.Completion,
          Point.map (W' := E.toAffine) (placeQbarMap F v)
              (if Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1
                then (0 : (E.toAffine ⁄ qbar).Point)
                else baseChangedTwoIsogenyOrigin qbar hb hdisc) =
            Point.map (W' := E.toAffine) (absAutOver F v.Completion σ).toAlgHom P - P) := by
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨P, fun σ ↦ ?_⟩
      have h : (placePointCoeff F v E).hom
          (if Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1 then (0 : pointRep E)
            else (baseChangedTwoIsogenyOrigin qbar hb hdisc : pointRep E)) =
          (absPointRep F v.Completion E).ρ σ P - P := hP σ
      by_cases hs : Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1
      · rw [ite_eq_left hs]
        exact (congrArg (placePointCoeff F v E).hom (ite_eq_left hs)).symm.trans h
      · rw [ite_eq_right hs]
        exact (congrArg (placePointCoeff F v E).hom (ite_eq_right hs)).symm.trans h
    · rintro ⟨P, hP⟩
      let P' : absPointRep F v.Completion E := P
      refine ⟨P', fun σ ↦ ?_⟩
      have h := hP σ
      show (placePointCoeff F v E).hom
          (if Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1 then (0 : pointRep E)
            else (baseChangedTwoIsogenyOrigin qbar hb hdisc : pointRep E)) =
          (absPointRep F v.Completion E).ρ σ P' - P'
      by_cases hs : Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1
      · rw [ite_eq_left hs] at h
        exact (congrArg (placePointCoeff F v E).hom (ite_eq_left hs)).trans h
      · rw [ite_eq_right hs] at h
        exact (congrArg (placePointCoeff F v E).hom (ite_eq_right hs)).trans h
  rw [hlhs_pt]
  let w_qbar : qbar := Kummer.root 2 t
  let wv : AlgebraicClosure v.Completion := placeQbarMap F v w_qbar
  have hwv : wv ^ 2 =
      algebraMap v.Completion (AlgebraicClosure v.Completion) (v.algebraUnits t : v.Completion) := by
    dsimp [wv]
    rw [← map_pow]
    have hr : w_qbar ^ 2 = algebraMap F qbar (t : F) :=
      (Kummer.root_pow (n := 2) t).trans (Subtype.ext rfl)
    rw [hr, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply F v.Completion (AlgebraicClosure v.Completion) (t : F)
  let algLv : Field.absoluteGaloisGroup v.Completion →
      (AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion) :=
    fun σ ↦ (show AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion
      from σ).toAlgHom
  have hfixed : ∀ x : AlgebraicClosure v.Completion,
      (∀ σ : Field.absoluteGaloisGroup v.Completion, algLv σ x = x) →
        x ∈ Set.range (algebraMap v.Completion (AlgebraicClosure v.Completion)) := by
    intro x hx
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := v.Completion) x).mpr hx
  have hbv : algebraMap F v.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
  have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
    have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
  have hloc_mem :
      localClassRestriction v (Additive.ofMul (QuotientGroup.mk t)) ∈
        localTwoIsogenyKummerSubgroup hb hdisc v ↔
      Additive.ofMul (QuotientGroup.mk (v.algebraUnits t)) ∈
        Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : v.Completion) ≠ 0) hbv hdv) :=
    Iff.rfl
  rw [hloc_mem,
    mem_kummerRange_iff_exists_point_coboundary
      (F := F) (L := v.Completion) (Ω := AlgebraicClosure v.Completion) hb hdisc hbv hdv
      algLv hfixed (v.algebraUnits t) wv hwv]
  refine exists_congr fun P ↦ forall_congr' fun σ ↦ ?_
  have hsym_iff : Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1 ↔ algLv σ wv = wv := by
    have hcomm := AlgHom.congr_fun (placeQbarMap_commutes F v σ) w_qbar
    change placeQbarMap F v (GKEquiv F (gkPlaceRestriction F v σ) w_qbar) =
      (absAutOver F v.Completion σ).toAlgHom wv at hcomm
    have habs : (absAutOver F v.Completion σ).toAlgHom wv = algLv σ wv := rfl
    rw [habs] at hcomm
    rw [Kummer.symbol_apply, div_eq_one_iff_eq (Kummer.root_ne (n := 2) t)]
    exact ⟨fun h ↦ hcomm.symm.trans (congrArg (placeQbarMap F v) h),
      fun h ↦ (placeQbarMap F v).injective (hcomm.trans h)⟩
  have hres_alg : ∀ σ : Field.absoluteGaloisGroup v.Completion,
      (algLv σ).restrictScalars F = (absAutOver F v.Completion σ).toAlgHom :=
    fun _ ↦ AlgHom.ext fun _ ↦ rfl
  rw [hres_alg σ]
  by_cases hs : Kummer.symbol hζ₂ t (gkPlaceRestriction F v σ) = 1
  · rw [ite_eq_left hs, map_zero, ite_eq_left (hsym_iff.mp hs), eq_comm]
  · have hns : algLv σ wv ≠ wv := fun h ↦ hs (hsym_iff.mpr h)
    rw [ite_eq_right hs, map_baseChangedTwoIsogenyOrigin hb hdisc (placeQbarMap F v),
      ite_eq_right hns, eq_comm]

theorem comap_pointSha_kummerToPointH1
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (pointSha F (twoIsogenyCurve F a b)).comap (kummerToPointH1 F hb hdisc) =
      ConcreteTwoIsogenySelmer F hb hdisc := by
  ext c
  change (∀ v : Place F, placePointH1Map F v (twoIsogenyCurve F a b)
      (kummerToPointH1 F hb hdisc c) = 0) ↔
    c ∈ ConcreteTwoIsogenySelmer F hb hdisc
  unfold ConcreteTwoIsogenySelmer
  rw [AddSubgroup.mem_iInf]
  exact forall_congr' fun v ↦
    placePointH1Map_kummerToPointH1_eq_zero_iff F hb hdisc v c

/-- Every `kummerToPointH1` class is killed by `nativeCoeffMap (pointRepTwoIsogenyHom F hb hdisc)`. -/
theorem nativeCoeffMap_twoIsogeny_kummerToPointH1
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (c : Additive (Descent.Classes F)) :
    ConcreteCategory.hom (nativeCoeffMap (pointRepTwoIsogenyHom F hb hdisc))
      (kummerToPointH1 F hb hdisc c) = 0 := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let hLC := locallyConstant_pointOrbit E
  let hLC' := locallyConstant_pointOrbit E'
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  have hc_eq : c = Additive.ofMul (QuotientGroup.mk t) := Additive.toMul.injective ht.symm
  rw [hc_eq]
  apply (discreteH1Comparison (pointRep E') hLC').injective
  rw [map_zero, discreteH1Comparison_natural (pointRepTwoIsogenyHom F hb hdisc) hLC hLC']
  apply Subtype.ext
  let z := galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t) (Kummer.symbol_pow hζ₂ t)
  have hz : (discreteH1Comparison (pointRep E) hLC
      (kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)))).val =
      groupCohomology.H1π (pointRep E) z := by
    rw [kummerToPointH1_ofMul_mk]
    dsimp [kummerUnitToPointH1]
    rw [LinearEquiv.apply_symm_apply]
  change groupCohomology.map (MonoidHom.id (GK F)) (pointRepTwoIsogenyHom F hb hdisc) 1
    (discreteH1Comparison (pointRep E) hLC
      (kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)))).val = 0
  rw [hz, groupCohomology.H1π_comp_map_apply]
  have hmap0 : groupCohomology.mapCocycles₁ (MonoidHom.id (GK F))
      (pointRepTwoIsogenyHom F hb hdisc) z = 0 := by
    apply Subtype.ext
    funext g
    change baseChangedTwoIsogenyHom (Ω := qbar) hb hdisc
      (if Kummer.symbol hζ₂ t g = 1 then 0 else baseChangedTwoIsogenyOrigin qbar hb hdisc) = 0
    split_ifs
    · exact map_zero _
    · exact (ker_baseChangedTwoIsogenyHom_iff hb hdisc _).mpr (Or.inr rfl)
  rw [hmap0, map_zero]

/-- Surjective homomorphism `ConcreteTwoIsogenySelmer F hb hdisc →+ (pointShaTwoIsogenyHom F hb hdisc).ker`
induced by `kummerToPointH1 F hb hdisc`. -/
def concreteSelmerToShaKer
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ConcreteTwoIsogenySelmer F hb hdisc →+ (pointShaTwoIsogenyHom F hb hdisc).ker where
  toFun c :=
    ⟨⟨kummerToPointH1 F hb hdisc c.1, by
        have hmem : c.1 ∈ (pointSha F (twoIsogenyCurve F a b)).comap (kummerToPointH1 F hb hdisc) := by
          rw [comap_pointSha_kummerToPointH1]
          exact c.2
        exact hmem⟩,
      Subtype.ext (nativeCoeffMap_twoIsogeny_kummerToPointH1 F hb hdisc c.1)⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' x y := Subtype.ext (Subtype.ext (map_add _ x.1 y.1))

set_option maxHeartbeats 800000 in
theorem concreteSelmerToShaKer_surjective
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (concreteSelmerToShaKer F hb hdisc) := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let hLC := locallyConstant_pointOrbit E
  let hLC' := locallyConstant_pointOrbit E'
  let hζ₂ : IsPrimitiveRoot (-1 : F) 2 := isPrimitiveRoot_neg_one_two
  rintro ⟨⟨x, hx_sha⟩, hx_ker⟩
  have hφx0 : ConcreteCategory.hom (nativeCoeffMap (pointRepTwoIsogenyHom F hb hdisc)) x = 0 :=
    congrArg Subtype.val hx_ker
  obtain ⟨z, hz_lc, hz_eq⟩ := (mem_continuousClasses_iff (pointRep E) _).mp
    (discreteH1Comparison (pointRep E) hLC x).prop
  have hmap_H1 : groupCohomology.H1π (pointRep E')
      (groupCohomology.mapCocycles₁ (MonoidHom.id (GK F))
        (pointRepTwoIsogenyHom F hb hdisc) z) = 0 := by
    rw [← groupCohomology.H1π_comp_map_apply, hz_eq]
    have hnat := discreteH1Comparison_natural (pointRepTwoIsogenyHom F hb hdisc) hLC hLC' x
    have h0 : (discreteH1Comparison (pointRep E') hLC'
        (ConcreteCategory.hom (nativeCoeffMap (pointRepTwoIsogenyHom F hb hdisc)) x)).val = 0 := by
      rw [hφx0, map_zero]; rfl
    exact (congrArg Subtype.val hnat).symm.trans h0
  obtain ⟨Q, hQ_fun⟩ := (groupCohomology.H1π_eq_zero_iff _).mp hmap_H1
  have hQ : ∀ g : GK F,
      baseChangedTwoIsogenyHom (Ω := qbar) hb hdisc (z g) = (pointRep E').ρ g Q - Q :=
    fun g ↦ (congrFun hQ_fun g).symm
  obtain ⟨P₀, hP₀⟩ := baseChangedTwoIsogenyHom_surjective (Ω := qbar) hb hdisc Q
  -- Subtract the coboundary `g ↦ g • P₀ - P₀` from `z` so that `z'(g) ∈ ker(φ) = {0, (0, 0)}`!
  let P₀' : pointRep E := P₀
  let dP₀ : groupCohomology.cocycles₁ (pointRep E) :=
    ⟨groupCohomology.d₀₁ (pointRep E) P₀', by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g₁ g₂
      change (pointRep E).ρ (g₁ * g₂) P₀' - P₀' =
        (pointRep E).ρ g₁ ((pointRep E).ρ g₂ P₀' - P₀') + ((pointRep E).ρ g₁ P₀' - P₀')
      rw [map_mul, Module.End.mul_apply, map_sub]
      abel⟩
  let z' : groupCohomology.cocycles₁ (pointRep E) := z - dP₀
  have hz'_class : groupCohomology.H1π (pointRep E) z' = groupCohomology.H1π (pointRep E) z := by
    change groupCohomology.H1π (pointRep E) (z - dP₀) = _
    rw [map_sub]
    have hd0 : groupCohomology.H1π (pointRep E) dP₀ = 0 :=
      (groupCohomology.H1π_eq_zero_iff dP₀).mpr ⟨P₀', rfl⟩
    rw [hd0, sub_zero]
  have hz'_lc : IsLocallyConstant (z' : GK F → pointRep E) := by
    have hd_lc : IsLocallyConstant (dP₀ : GK F → pointRep E) :=
      (hLC P₀').sub (IsLocallyConstant.const P₀')
    exact hz_lc.sub hd_lc
  let T : pointRep E := baseChangedTwoIsogenyOrigin qbar hb hdisc
  have hz'_ker : ∀ g : GK F, z' g = (0 : pointRep E) ∨ z' g = T := by
    intro g
    refine (ker_baseChangedTwoIsogenyHom_iff hb hdisc (z' g)).mp ?_
    let zg : (E.toAffine ⁄ qbar).Point := z g
    have hsub_eq : (z' g : (E.toAffine ⁄ qbar).Point) =
        zg - (Point.map (W' := E.toAffine) (GKEquiv F g).toAlgHom P₀ - P₀) := rfl
    rw [hsub_eq, map_sub, map_sub]
    have hgQ : baseChangedTwoIsogenyHom (Ω := qbar) hb hdisc zg =
        (pointRep E').ρ g Q - Q := hQ g
    have hcommP₀ : baseChangedTwoIsogenyHom (Ω := qbar) hb hdisc
        (Point.map (W' := E.toAffine) (GKEquiv F g).toAlgHom P₀) =
        (pointRep E').ρ g Q := by
      rw [← hP₀]
      exact baseChangedTwoIsogenyHom_comm_map hb hdisc (GKEquiv F g).toAlgHom P₀
    rw [hgQ, hcommP₀, hP₀]
    exact sub_self _
  -- Extract the quadratic Galois character `χ : GalChar F` from `z'`
  have hz'_coc : ∀ g₁ g₂ : GK F, z' (g₁ * g₂) = z' g₂ + z' g₁ := by
    intro g₁ g₂
    have hm := (groupCohomology.mem_cocycles₁_iff z').mp z'.prop g₁ g₂
    have hfix : (pointRep E).ρ g₁ (z' g₂) = z' g₂ := by
      rcases hz'_ker g₂ with h0 | hT
      · rw [h0, map_zero]
      · rw [hT]; exact map_baseChangedTwoIsogenyOrigin hb hdisc (GKEquiv F g₁).toAlgHom
    rwa [hfix] at hm
  have hT_ne : T ≠ (0 : pointRep E) := baseChangedTwoIsogenyOrigin_ne_zero qbar hb hdisc
  have hT2 : T + T = (0 : pointRep E) := baseChangedTwoIsogenyOrigin_add_self qbar hb hdisc
  let χ : GalChar F :=
    { toFun := fun g ↦ if z' g = (0 : pointRep E) then (1 : qbar) else (-1 : qbar)
      map_one' := by
        change (if z' 1 = (0 : pointRep E) then (1 : qbar) else (-1 : qbar)) = 1
        rw [groupCohomology.cocycles₁_map_one, ite_eq_left rfl]
      map_mul' := fun g₁ g₂ ↦ by
        change (if z' (g₁ * g₂) = (0 : pointRep E) then (1 : qbar) else (-1 : qbar)) =
          (if z' g₁ = (0 : pointRep E) then (1 : qbar) else (-1 : qbar)) *
            (if z' g₂ = (0 : pointRep E) then (1 : qbar) else (-1 : qbar))
        rw [hz'_coc g₁ g₂]
        rcases hz'_ker g₁ with h1 | h1 <;> rcases hz'_ker g₂ with h2 | h2
        · rw [h1, h2, add_zero, ite_eq_left rfl, mul_one]
        · rw [h1, h2, add_zero, ite_eq_right hT_ne, ite_eq_left rfl, one_mul]
        · rw [h1, h2, zero_add, ite_eq_right hT_ne, ite_eq_left rfl, mul_one]
        · rw [h1, h2, hT2, ite_eq_left rfl, ite_eq_right hT_ne]; norm_num
      isOpen_ker := by
        rw [MonoidHom.coe_ker]
        exact (hz'_lc.comp (fun P : pointRep E ↦
          if P = (0 : pointRep E) then (1 : qbar) else (-1 : qbar))).isOpen_fiber 1 }
  have hχ2 : χ ^ 2 = 1 := by
    apply CFT.Char.ext
    intro g
    rw [CFT.Char.pow_apply, CFT.Char.one_apply]
    change (if z' g = (0 : pointRep E) then (1 : qbar) else (-1 : qbar)) ^ 2 = 1
    split_ifs <;> norm_num
  obtain ⟨t, ht_sym⟩ := Selmer.exists_symbol_eq hζ₂ χ hχ2
  have hcoc_eq : galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t)
      (Kummer.symbol_pow hζ₂ t) = z' := by
    apply Subtype.ext
    funext g
    change (if Kummer.symbol hζ₂ t g = 1 then (0 : pointRep E) else T) = z' g
    rw [ht_sym]
    change (if (if z' g = (0 : pointRep E) then (1 : qbar) else (-1 : qbar)) = 1
      then (0 : pointRep E) else T) = z' g
    have hneg1_ne : (-1 : qbar) ≠ 1 := by norm_num
    rcases hz'_ker g with h0 | hT
    · rw [h0, ite_eq_left rfl, ite_eq_left rfl]
    · rw [hT, ite_eq_right hT_ne, ite_eq_right hneg1_ne]
  have hkum_eq : kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)) = x := by
    apply (discreteH1Comparison (pointRep E) hLC).injective
    apply Subtype.ext
    rw [kummerToPointH1_ofMul_mk]
    dsimp [kummerUnitToPointH1]
    rw [LinearEquiv.apply_symm_apply]
    change groupCohomology.H1π (pointRep E)
      (galCharPointCocycle F hb hdisc (Kummer.symbol hζ₂ t) _) = _
    rw [hcoc_eq, hz'_class, hz_eq]
  have ht_sel : Additive.ofMul (QuotientGroup.mk t) ∈ ConcreteTwoIsogenySelmer F hb hdisc := by
    rw [← comap_pointSha_kummerToPointH1]
    change kummerToPointH1 F hb hdisc (Additive.ofMul (QuotientGroup.mk t)) ∈ pointSha F E
    rw [hkum_eq]
    exact hx_sha
  refine ⟨⟨Additive.ofMul (QuotientGroup.mk t), ht_sel⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hkum_eq

/-- **Exact Cardinality Identity `#ConcreteTwoIsogenySelmer = twoIsogenySelmerOrder`**:
Over every algebraic number field `F`, the concrete local-everywhere Kummer `φ`-Selmer group
has cardinality equal to `twoIsogenySelmerOrder F hb hdisc = #im(δ_{φ, F}) · #Ш(E/F)[φ]`. -/
theorem card_concreteTwoIsogenySelmer_eq
    (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (ConcreteTwoIsogenySelmer F hb hdisc) = twoIsogenySelmerOrder F hb hdisc := by
  have _ : Finite (ConcreteTwoIsogenySelmer F hb hdisc) :=
    (concreteTwoIsogenySelmer_poitouTate_balance F hb hdisc).1
  let f := concreteSelmerToShaKer F hb hdisc
  have hf_surj := concreteSelmerToShaKer_surjective F hb hdisc
  have hker_card :
      Nat.card f.ker =
        Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc)) := by
    have hsub : Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc) ⊆
        (ConcreteTwoIsogenySelmer F hb hdisc : Set _) := by
      intro c hc
      rw [← comap_pointSha_kummerToPointH1]
      change kummerToPointH1 F hb hdisc c ∈ pointSha F (twoIsogenyCurve F a b)
      rw [(kummerToPointH1_eq_zero_iff F hb hdisc c).mpr hc]
      exact (pointSha F (twoIsogenyCurve F a b)).zero_mem
    refine Nat.card_congr
      { toFun := fun k ↦ ⟨k.1.1, (kummerToPointH1_eq_zero_iff F hb hdisc k.1.1).mp
          (congrArg (fun y ↦ y.1.1) k.2)⟩
        invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩,
          Subtype.ext (Subtype.ext ((kummerToPointH1_eq_zero_iff F hb hdisc y.1).mpr y.2))⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
  have hlag := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf_surj, AddSubgroup.card_top,
    hker_card] at hlag
  exact hlag.symm

/-- Range identity between `dualTwoIsogenyKummerHom` on `(a, b)` and `twoIsogenyKummerHom` on
`(-2 * a, a² - 4 b)` over any field `K` of characteristic `≠ 2`. -/
private theorem range_dualTwoIsogenyKummerHom_eq_codomain
    {K : Type*} [Field K] [DecidableEq K]
    {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Set.range (dualTwoIsogenyKummerHom h2 hb hdisc) =
      Set.range (twoIsogenyKummerHom h2 hdisc (twoIsogenyDualDisc_ne_zero h2 hb)) := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  let eqv := (affineCurveEqPointEquiv
      (congrArg WeierstrassCurve.toAffine (twoIsogenyHalfChange_smul (a := a) (b := b) h2).symm)).trans
    (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b))
  have hcomm : ∀ R : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point,
      dualTwoIsogenyKummerHom h2 hb hdisc (eqv R) =
        twoIsogenyKummerHom h2 hdisc hdisc' R := by
    intro R
    rcases R with _ | ⟨X', Y', hns'⟩
    · change dualTwoIsogenyKummerHom h2 hb hdisc (eqv 0) = twoIsogenyKummerHom h2 hdisc hdisc' 0
      rw [map_zero, map_zero, map_zero]
    · change Additive.ofMul (twoIsogenySelfKummerFun (eqv (Point.some X' Y' hns'))) =
        Additive.ofMul (twoIsogenySelfKummerFun (Point.some X' Y' hns'))
      congr 1
      change twoIsogenySelfKummerFun
          (Point.some (variableChangeX (twoIsogenyHalfChange h2) X')
            (variableChangeY (twoIsogenyHalfChange h2) X' Y') _) =
        twoIsogenySelfKummerFun (Point.some X' Y' hns')
      have hX_eq : variableChangeX (twoIsogenyHalfChange h2) X' = (2 : K)⁻¹ ^ 2 * X' := by
        simp [variableChangeX, twoIsogenyHalfChange]
      by_cases hX' : X' = 0
      · subst hX'
        have hXs0 : variableChangeX (twoIsogenyHalfChange h2) 0 = 0 := by
          rw [hX_eq, mul_zero]
        simp only [twoIsogenySelfKummerFun, hXs0, ↓reduceIte]
        have h16b : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (4 * 4) * b := by ring
        rw [h16b, Descent.classOf_mul (mul_ne_zero h4 h4) hb, Descent.classOf_square,
          one_mul (M := Descent.Classes K)]
      · have hXs_ne : variableChangeX (twoIsogenyHalfChange h2) X' ≠ 0 := by
          rw [hX_eq]
          exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2)) hX'
        simp only [twoIsogenySelfKummerFun, hX', hXs_ne, ↓reduceIte]
        rw [hX_eq, sq, Descent.classOf_mul (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero h2)) hX',
          Descent.classOf_square, one_mul (M := Descent.Classes K)]
  ext c
  simp only [Set.mem_range]
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨eqv.symm P, ?_⟩
    rw [← hcomm (eqv.symm P), eqv.apply_symm_apply]
  · rintro ⟨R, rfl⟩
    exact ⟨eqv R, hcomm R⟩

private theorem baseChangedDualTwoIsogenyHom_eq_halfChange
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (R : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point) :
    baseChangedDualTwoIsogenyHom hb hdisc R =
      eqVariableChangePointEquiv (Ω := Ω)
        (twoIsogenyHalfChange (two_ne_zero : (2 : F) ≠ 0))
        (twoIsogenyHalfChange_smul (two_ne_zero : (2 : F) ≠ 0))
        (baseChangedTwoIsogenyHom hdisc
          (twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb) R) := by
  let C : VariableChange F := twoIsogenyHalfChange (two_ne_zero : (2 : F) ≠ 0)
  have hC : C • twoIsogenyCurve F a b = twoIsogenyCodomain F (-2 * a) (a ^ 2 - 4 * b) :=
    twoIsogenyHalfChange_smul (two_ne_zero : (2 : F) ≠ 0)
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 :=
    twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap F Ω) 2]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  have hbΩ : algebraMap F Ω b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
  have hdΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
    have hm : algebraMap F Ω (a ^ 2 - 4 * b) =
        (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  have hdΩ' : (-2 * algebraMap F Ω a) ^ 2 - 4 * ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) ≠ 0 :=
    twoIsogenyDualDisc_ne_zero h2Ω hbΩ
  have hdΩ_map : algebraMap F Ω (a ^ 2 - 4 * b) ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  have hdΩ'_map : (algebraMap F Ω (-2 * a)) ^ 2 - 4 * algebraMap F Ω (a ^ 2 - 4 * b) ≠ 0 := by
    have hm : algebraMap F Ω ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
        (algebraMap F Ω (-2 * a)) ^ 2 - 4 * algebraMap F Ω (a ^ 2 - 4 * b) := by
      simp [map_sub, map_pow, map_mul, map_neg, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc'
  rcases R with _ | ⟨X, Y, hnsR⟩
  · change baseChangedDualTwoIsogenyHom hb hdisc 0 =
      eqVariableChangePointEquiv (Ω := Ω) C hC (baseChangedTwoIsogenyHom hdisc hdisc' 0)
    rw [map_zero, map_zero, map_zero]
  · by_cases hX : X = 0
    · have h1 : baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) = 0 := by
        unfold baseChangedDualTwoIsogenyHom dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        obtain ⟨hns₁, h₁⟩ := affineCurveEqPointEquiv_some_coords _ hnsR
        rw [h₁]
        have heq0 : twoIsogenyHom h2Ω hdΩ hdΩ' (Point.some X Y hns₁) = 0 := by
          change twoIsogenyFun h2Ω hdΩ hdΩ' (Point.some X Y hns₁) = 0
          rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2Ω hdΩ hdΩ' hns₁ hX, twoIsogenyFun_origin]
        rw [heq0, map_zero, map_zero, map_zero]
      have h2 : baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR) = 0 := by
        unfold baseChangedTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        obtain ⟨hns₁, h₁⟩ := affineCurveEqPointEquiv_some_coords _ hnsR
        rw [h₁]
        have heq0 : twoIsogenyHom h2Ω hdΩ_map hdΩ'_map (Point.some X Y hns₁) = 0 := by
          change twoIsogenyFun h2Ω hdΩ_map hdΩ'_map (Point.some X Y hns₁) = 0
          rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2Ω hdΩ_map hdΩ'_map hns₁ hX,
            twoIsogenyFun_origin]
        rw [heq0, map_zero]
      change baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) =
        eqVariableChangePointEquiv (Ω := Ω) C hC
          (baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR))
      rw [h1, h2, map_zero]
    · have hvc_some : ∀ {D : VariableChange Ω} {W : WeierstrassCurve Ω}
          {u v : Ω} (huv : (D • W).toAffine.Nonsingular u v),
          ∃ hns' : W.toAffine.Nonsingular (variableChangeX D u) (variableChangeY D u v),
            variableChangePointEquiv D W (Point.some u v huv) =
              Point.some (W' := W.toAffine) (variableChangeX D u) (variableChangeY D u v) hns' :=
        fun _ ↦ ⟨_, rfl⟩
      have h1_ex : ∃ hns₁,
          baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) =
            Point.some (W' := (twoIsogenyCurve F a b).toAffine ⁄ Ω)
              (variableChangeX (twoIsogenyHalfChange h2Ω)
                (twoIsogenyX (-2 * algebraMap F Ω a)
                  ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X))
              (variableChangeY (twoIsogenyHalfChange h2Ω)
                (twoIsogenyX (-2 * algebraMap F Ω a)
                  ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X)
                (twoIsogenyY ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X Y)) hns₁ := by
        unfold baseChangedDualTwoIsogenyHom dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        obtain ⟨hns_a, ha_eq⟩ := affineCurveEqPointEquiv_some_coords _ hnsR
        rw [ha_eq]
        have hfun_eq : twoIsogenyHom h2Ω hdΩ hdΩ'
            (Point.some X Y hns_a) =
            Point.some (twoIsogenyX (-2 * algebraMap F Ω a)
                ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X)
              (twoIsogenyY ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X Y)
              (twoIsogenyCodomain_nonsingular_of_point h2Ω hdΩ hdΩ' hX
                ((twoIsogenyCurve_nonsingular_iff h2Ω hdΩ hdΩ' X Y).mp hns_a)) :=
          twoIsogenyFun_some_of_ne_zero h2Ω hdΩ hdΩ' hns_a hX
        rw [hfun_eq]
        obtain ⟨hns_b, hb_eq⟩ := affineCurveEqPointEquiv_some_coords
          (congrArg WeierstrassCurve.toAffine
            (twoIsogenyHalfChange_smul (a := algebraMap F Ω a) (b := algebraMap F Ω b) h2Ω).symm) _
        rw [hb_eq]
        obtain ⟨hns_c, hc_eq⟩ := hvc_some hns_b
        rw [hc_eq]
        obtain ⟨hns_d, hd_eq⟩ := affineCurveEqPointEquiv_some_coords _ hns_c
        exact ⟨hns_d, hd_eq⟩
      have h2_ex : ∃ hns₂,
          eqVariableChangePointEquiv (Ω := Ω) C hC
              (baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR)) =
            Point.some (W' := (twoIsogenyCurve F a b).toAffine ⁄ Ω)
              (variableChangeX (C.baseChange Ω)
                (twoIsogenyX (algebraMap F Ω (-2 * a))
                  (algebraMap F Ω (a ^ 2 - 4 * b)) X))
              (variableChangeY (C.baseChange Ω)
                (twoIsogenyX (algebraMap F Ω (-2 * a))
                  (algebraMap F Ω (a ^ 2 - 4 * b)) X)
                (twoIsogenyY (algebraMap F Ω (a ^ 2 - 4 * b)) X Y)) hns₂ := by
        have hmid_ex : ∃ hns_mid,
            baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR) =
              Point.some (W' := (twoIsogenyCodomain F (-2 * a) (a ^ 2 - 4 * b)).toAffine ⁄ Ω)
                (twoIsogenyX (algebraMap F Ω (-2 * a))
                  (algebraMap F Ω (a ^ 2 - 4 * b)) X)
                (twoIsogenyY (algebraMap F Ω (a ^ 2 - 4 * b)) X Y) hns_mid := by
          unfold baseChangedTwoIsogenyHom
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
          obtain ⟨hns₁, h₁⟩ := affineCurveEqPointEquiv_some_coords _ hnsR
          rw [h₁]
          have hfun_eq : twoIsogenyHom h2Ω hdΩ_map hdΩ'_map
              (Point.some X Y hns₁) =
              Point.some (twoIsogenyX (algebraMap F Ω (-2 * a))
                  (algebraMap F Ω (a ^ 2 - 4 * b)) X)
                (twoIsogenyY (algebraMap F Ω (a ^ 2 - 4 * b)) X Y)
                (twoIsogenyCodomain_nonsingular_of_point h2Ω hdΩ_map hdΩ'_map hX
                  ((twoIsogenyCurve_nonsingular_iff h2Ω hdΩ_map hdΩ'_map X Y).mp hns₁)) :=
            twoIsogenyFun_some_of_ne_zero h2Ω hdΩ_map hdΩ'_map hns₁ hX
          rw [hfun_eq]
          exact affineCurveEqPointEquiv_some_coords _ _
        obtain ⟨hns_mid, hmid⟩ := hmid_ex
        rw [hmid]
        unfold eqVariableChangePointEquiv baseChangedVariableChangePointEquiv
        simp only [AddEquiv.trans_apply]
        obtain ⟨hns_a, ha_eq⟩ := affineCurveEqPointEquiv_some_coords _ hns_mid
        rw [ha_eq]
        obtain ⟨hns_b, hb_eq⟩ := affineCurveEqPointEquiv_some_coords _ hns_a
        rw [hb_eq]
        obtain ⟨hns_c, hc_eq⟩ := hvc_some hns_b
        rw [hc_eq]
        obtain ⟨hns_d, hd_eq⟩ := affineCurveEqPointEquiv_some_coords _ hns_c
        exact ⟨hns_d, hd_eq⟩
      obtain ⟨_, h1⟩ := h1_ex
      obtain ⟨_, h2⟩ := h2_ex
      change baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) =
        eqVariableChangePointEquiv (Ω := Ω) C hC
          (baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR))
      rw [h1, h2, Point.some.injEq]
      have hu_val : ((C.baseChange Ω).u : Ω) = (2 : Ω)⁻¹ := by
        change (Units.map (algebraMap F Ω).toMonoidHom (Units.mk0 (2 : F) two_ne_zero)⁻¹ : Ω) =
          (2 : Ω)⁻¹
        rw [map_inv, Units.val_inv_eq_inv_val, Units.coe_map]
        simp [map_ofNat]
      have hr_val : (C.baseChange Ω).r = 0 := by
        simp [C, twoIsogenyHalfChange, VariableChange.baseChange, VariableChange.map]
      have hs_val : (C.baseChange Ω).s = 0 := by
        simp [C, twoIsogenyHalfChange, VariableChange.baseChange, VariableChange.map]
      have ht_val : (C.baseChange Ω).t = 0 := by
        simp [C, twoIsogenyHalfChange, VariableChange.baseChange, VariableChange.map]
      simp only [variableChangeX, variableChangeY, hu_val, hr_val, hs_val, ht_val,
        twoIsogenyHalfChange, Units.val_inv_eq_inv_val, Units.val_mk0,
        map_mul, map_neg, map_sub, map_pow, map_ofNat]
      exact ⟨trivial, trivial⟩

/-- **Exact Dual Cardinality Identity `#ConcreteDualTwoIsogenySelmer = dualTwoIsogenySelmerOrder`**:
Over every algebraic number field `F`, the concrete dual Kummer `φ̂`-Selmer group has cardinality
equal to `dualTwoIsogenySelmerOrder F hb hdisc = #im(δ_{φ̂, F}) · #Ш(E'/F)[φ̂]`. -/
theorem card_concreteDualTwoIsogenySelmer_eq
    (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (ConcreteDualTwoIsogenySelmer F hb hdisc) = dualTwoIsogenySelmerOrder F hb hdisc := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 :=
    twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb
  -- 1. `ConcreteDualTwoIsogenySelmer F hb hdisc = ConcreteTwoIsogenySelmer F hdisc hdisc'`
  have hloc_eq : ∀ v : Place F,
      localDualTwoIsogenyKummerSubgroup hb hdisc v =
        localTwoIsogenyKummerSubgroup hdisc hdisc' v := by
    intro v
    ext c
    change c ∈ Set.range (dualTwoIsogenyKummerHom _ _ _) ↔
      c ∈ Set.range (twoIsogenyKummerHom _ _ _)
    have h2v : (2 : v.Completion) ≠ 0 := two_ne_zero
    have hbv : algebraMap F v.Completion b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
    have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
      have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
          (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
    have hr := range_dualTwoIsogenyKummerHom_eq_codomain h2v hbv hdv
    have hrange_congr : ∀ {a₁ a₂ b₁ b₂ : v.Completion}
        (h2 : (2 : v.Completion) ≠ 0)
        (hb₁ : b₁ ≠ 0) (hd₁ : a₁ ^ 2 - 4 * b₁ ≠ 0)
        (hb₂ : b₂ ≠ 0) (hd₂ : a₂ ^ 2 - 4 * b₂ ≠ 0)
        (ha : a₁ = a₂) (hb_eq : b₁ = b₂),
        Set.range (twoIsogenyKummerHom h2 hb₁ hd₁) =
          Set.range (twoIsogenyKummerHom h2 hb₂ hd₂) := by
      intro a₁ a₂ b₁ b₂ _ _ _ _ _ ha hb_eq
      subst ha; subst hb_eq; rfl
    have hr2 : Set.range (twoIsogenyKummerHom h2v hdv (twoIsogenyDualDisc_ne_zero h2v hbv)) =
        Set.range (twoIsogenyKummerHom h2v
          ((map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc)
          (by
            have hm : algebraMap F v.Completion ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
                (algebraMap F v.Completion (-2 * a)) ^ 2 -
                  4 * algebraMap F v.Completion (a ^ 2 - 4 * b) := by
              simp [map_sub, map_pow, map_mul, map_neg, map_ofNat]
            rw [← hm]
            exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc')) := by
      refine hrange_congr h2v hdv (twoIsogenyDualDisc_ne_zero h2v hbv) _ _ ?_ ?_
      · simp [map_mul, map_neg, map_ofNat]
      · simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [hr, hr2]
  have hsel_eq : ConcreteDualTwoIsogenySelmer F hb hdisc =
      ConcreteTwoIsogenySelmer F hdisc hdisc' := by
    unfold ConcreteDualTwoIsogenySelmer ConcreteTwoIsogenySelmer
    exact iInf_congr fun v ↦ by rw [hloc_eq v]
  -- 2. `(pointShaDualTwoIsogenyHom F hb hdisc).ker = (pointShaTwoIsogenyHom F hdisc hdisc').ker`
  let C : VariableChange F := twoIsogenyHalfChange (two_ne_zero : (2 : F) ≠ 0)
  have hC : C • twoIsogenyCurve F a b = twoIsogenyCodomain F (-2 * a) (a ^ 2 - 4 * b) :=
    twoIsogenyHalfChange_smul (two_ne_zero : (2 : F) ≠ 0)
  have hsha_comp : ∀ y : pointSha F (twoIsogenyCodomain F a b),
      pointShaDualTwoIsogenyHom F hb hdisc y =
        pointShaEquiv_eqVariableChange F C hC (pointShaTwoIsogenyHom F hdisc hdisc' y) := by
    intro y
    apply Subtype.ext
    let E' := twoIsogenyCodomain F a b
    let E'' := twoIsogenyCodomain F (-2 * a) (a ^ 2 - 4 * b)
    let E := twoIsogenyCurve F a b
    let hLC' := locallyConstant_pointOrbit E'
    let hLC'' := locallyConstant_pointOrbit E''
    let hLC := locallyConstant_pointOrbit E
    apply (discreteH1Comparison (pointRep E) hLC).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
      (discreteH1Comparison (pointRep E') hLC' y.1).prop
    change (discreteH1Comparison (pointRep E) hLC
        (ConcreteCategory.hom (nativeCoeffMap (pointRepDualTwoIsogenyHom F hb hdisc)) y.1)).val =
      (discreteH1Comparison (pointRep E) hLC
        (ConcreteCategory.hom (nativeCoeffMap (pointRepHom_eqVariableChange F C hC))
          (ConcreteCategory.hom (nativeCoeffMap (pointRepTwoIsogenyHom F hdisc hdisc')) y.1))).val
    rw [discreteH1Comparison_natural (pointRepDualTwoIsogenyHom F hb hdisc) hLC' hLC,
      discreteH1Comparison_natural (pointRepHom_eqVariableChange F C hC) hLC'' hLC,
      discreteH1Comparison_natural (pointRepTwoIsogenyHom F hdisc hdisc') hLC' hLC'']
    change groupCohomology.map (MonoidHom.id (GK F)) (pointRepDualTwoIsogenyHom F hb hdisc) 1
        (discreteH1Comparison (pointRep E') hLC' y.1).val =
      groupCohomology.map (MonoidHom.id (GK F)) (pointRepHom_eqVariableChange F C hC) 1
        (groupCohomology.map (MonoidHom.id (GK F)) (pointRepTwoIsogenyHom F hdisc hdisc') 1
          (discreteH1Comparison (pointRep E') hLC' y.1).val)
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply,
      groupCohomology.H1π_comp_map_apply]
    congr 1
    apply Subtype.ext
    funext g
    exact baseChangedDualTwoIsogenyHom_eq_halfChange (Ω := qbar) hb hdisc (z g)
  have hker_eq : (pointShaDualTwoIsogenyHom F hb hdisc).ker =
      (pointShaTwoIsogenyHom F hdisc hdisc').ker := by
    ext y
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hsha_comp y, AddEquiv.map_eq_zero_iff]
  rw [hsel_eq, card_concreteTwoIsogenySelmer_eq F hdisc hdisc']
  unfold dualTwoIsogenySelmerOrder twoIsogenySelmerOrder
  rw [range_dualTwoIsogenyKummerHom_eq_codomain (two_ne_zero : (2 : F) ≠ 0) hb hdisc, hker_eq]

/-- **Unconditional Poitou–Tate Cohomological `2`-Isogeny Selmer–Tamagawa Master Balance**:
Over every algebraic number field `F : IntermediateField ℚ ℂ`, whenever dyadic local Hasse–Weil
Euler polynomials agree (`HasDyadicTwoIsogenyEulerEq F a b`), the cohomological Selmer orders
`twoIsogenySelmerOrder F hb hdisc` and `dualTwoIsogenySelmerOrder F hb hdisc` satisfy:
`(dualTwoIsogenySelmerOrder F hb hdisc : ℝ) *
  (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
  (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal) =
(twoIsogenySelmerOrder F hb hdisc : ℝ) *
  (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
  (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal)`. -/
theorem twoIsogeny_poitouTate_selmer_tamagawa_balance
    (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hDyadic : HasDyadicTwoIsogenyEulerEq F a b) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    (dualTwoIsogenySelmerOrder F hb hdisc : ℝ) *
      (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
      (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal) =
    (twoIsogenySelmerOrder F hb hdisc : ℝ) *
      (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
      (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal) := by
  rw [← card_concreteDualTwoIsogenySelmer_eq F hb hdisc,
    ← card_concreteTwoIsogenySelmer_eq F hb hdisc]
  exact (concreteTwoIsogenySelmer_poitouTate_balance F hb hdisc).2.2 hDyadic

/-- **Milne `2`-Isogeny `StrongBSD` Transfer with `hPT_fin` Eliminated Unconditionally by
Poitou–Tate Selmer Duality**:
Given `HasTwoIsogenyLSeriesEq F a b`, `HasDyadicTwoIsogenyEulerEq F a b`, and Cassels–Tate
`Ш`-duality `(pointShaTwoIsogenyHom F hb hdisc).range.index =
Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker`, `bsdLeadingTerm` and `StrongBSD` transfer
across every `2`-isogeny over any number field `F` with **zero Selmer–Tamagawa hypothesis**. -/
theorem strongBSD_twoIsogeny_of_shaDuality
    (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hL : HasTwoIsogenyLSeriesEq F a b)
    (hDyadic : HasDyadicTwoIsogenyEulerEq F a b)
    (hE : letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
      StrongBSD F (twoIsogenyCurve F a b))
    (hCT : (pointShaTwoIsogenyHom F hb hdisc).range.index =
      Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    bsdLeadingTerm F (twoIsogenyCodomain F a b) = bsdLeadingTerm F (twoIsogenyCurve F a b) ∧
      StrongBSD F (twoIsogenyCodomain F a b) :=
  strongBSD_twoIsogeny_of_milneDuality F hb hdisc hL hE hCT
    (twoIsogeny_poitouTate_selmer_tamagawa_balance F hb hdisc hDyadic)

end CohomologicalSelmerBridgeAndPoitouTateDuality

end TruthMines.Results.BirchSwinnertonDyer

end
