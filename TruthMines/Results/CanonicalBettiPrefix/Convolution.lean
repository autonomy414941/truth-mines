module

public import TruthMines.Results.CanonicalBettiPrefix.TensorResolution

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape ModuleCat Module LocalBettiGrowth IsLocalRing
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (A B : AugAlg) (X : FiniteMod A) (Y : FiniteMod B)

/-- The native Tor of the product resolves by the finite direct sum of
the residue tensors of all bidegree blocks. -/
def tensorTorIso (n : ℕ) :
    (((Tor (ModuleCat (A.tensor B)) n).obj (ModuleCat.of (A.tensor B) (ResidueField (A.tensor B)))).obj
      (extObj A B X.obj Y.obj)) ≅
      (FiniteMod.residueTensor (R:=A.tensor B)).obj ((tensorResolution A B X Y).complex.X n) := by
  let T := FiniteMod.residueTensor (R:=A.tensor B)
  letI : T.Additive := inferInstanceAs ((FiniteMod.residueTensor (R:=A.tensor B)).Additive)
  let K := (T.mapHomologicalComplex (.down ℕ)).obj (tensorResolution A B X Y).complex
  refine (tensorResolution A B X Y).isoLeftDerivedObj T n ≪≫ ?_
  change (K.sc n).homology ≅ (K.sc n).X₂
  exact (ShortComplex.LeftHomologyData.ofZeros (K.sc n)
    (tensorResolution_minimal A B X Y _ _) (tensorResolution_minimal A B X Y _ _)).homologyIso

private def residueBlocks (n : ℕ) (p : degIndex n) : ModuleCat (A.tensor B) :=
  (FiniteMod.residueTensor (R:=A.tensor B)).obj (extBlocks X.complex Y.complex n p)

private def tensorTorPiIso (n : ℕ) :
    (((Tor (ModuleCat (A.tensor B)) n).obj (ModuleCat.of (A.tensor B) (ResidueField (A.tensor B)))).obj
      (extObj A B X.obj Y.obj)) ≅ ModuleCat.of (A.tensor B) (∀ p : degIndex n, residueBlocks A B X Y n p) :=
  tensorTorIso A B X Y n ≪≫
    preservesColimitIso (FiniteMod.residueTensor (R:=A.tensor B))
      (Discrete.functor (extBlocks X.complex Y.complex n)) ≪≫
    HasColimit.isoOfNatIso (show (Discrete.functor (extBlocks X.complex Y.complex n) ⋙
        FiniteMod.residueTensor (R:=A.tensor B)) ≅ Discrete.functor (residueBlocks A B X Y n) from
      Discrete.natIso (fun p : Discrete (degIndex n) => Iso.refl (residueBlocks A B X Y n p.as))) ≪≫
    (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _

private theorem residueBlock_length (n : ℕ) (p : degIndex n) :
    Module.length (A.tensor B) (residueBlocks A B X Y n p) =
      ((X.rank p.1.1 * Y.rank p.1.2 : ℕ) : ℕ∞) := by
  let C := A.tensor B
  let e := (FiniteMod.residueTensor (R:=C)).mapIso
    (extFreeIso A B (Fin (X.rank p.1.1)) (Fin (Y.rank p.1.2)))
  change Module.length C ((FiniteMod.residueTensor (R:=C)).obj
    (extObj A B (X.term p.1.1) (Y.term p.1.2))) = _
  rw [e.toLinearEquiv.length_eq]
  change Module.length C (ResidueField C ⊗[C] (Fin (X.rank p.1.1) × Fin (Y.rank p.1.2) →₀ C)) = _
  rw [Module.length_eq_of_surjective (R:=ResidueField C) (S:=C) residue_surjective,
    Module.length_eq_finrank,Module.finrank_tensorProduct,Module.finrank_self,
    Module.finrank_finsupp_self,one_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

private theorem sum_degIndex {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ×ℕ → M) :
    ∑ p : degIndex n, f p.1 = ∑ p ∈ Finset.antidiagonal n, f p := by
  classical
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_antidiagonal.mpr p.2
  · intro p hp q hq h
    exact Subtype.ext h
  · intro p hp
    exact ⟨⟨p,Finset.mem_antidiagonal.mp hp⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

/-- The length of the true native Tor is finite, and equals the
convolution of the two actual minimal free ranks. -/
theorem tensor_bettiLength (n : ℕ) :
    bettiLength (A.tensor B) (extObj A B X.obj Y.obj) n =
      ((∑ p ∈ Finset.antidiagonal n, X.rank p.1 * Y.rank p.2 : ℕ) : ℕ∞) := by
  change Module.length (A.tensor B)
    (((Tor (ModuleCat (A.tensor B)) n).obj (ModuleCat.of (A.tensor B) (ResidueField (A.tensor B)))).obj
      (extObj A B X.obj Y.obj)) = _
  rw [(tensorTorPiIso A B X Y n).toLinearEquiv.length_eq,Module.length_pi_of_fintype]
  simp only [residueBlock_length, Nat.cast_sum]
  exact sum_degIndex n (fun p => ((X.rank p.1 * Y.rank p.2 : ℕ) : ℕ∞))

/-- The ordinary canonical Betti series is multiplicative for genuine
finite-dimensional augmented local tensor product algebras. -/
theorem canonicalBetti_tensor (n : ℕ) :
    canonicalBetti (A.tensor B) n =
      ∑ p ∈ Finset.antidiagonal n, canonicalBetti A p.1 * canonicalBetti B p.2 := by
  let C := A.tensor B
  let F := (Tor (ModuleCat C) n).obj (ModuleCat.of C (ResidueField C))
  let e := F.mapIso (extCanonicalIso A B)
  have hLen : bettiLength C (canonicalModule C) n =
      bettiLength C (extObj A B (canonicalModule A) (canonicalModule B)) n :=
    e.toLinearEquiv.length_eq.symm
  change (bettiLength C (canonicalModule C) n).toNat = _
  rw [hLen]
  have h := tensor_bettiLength A B (canonicalFiniteMod A) (canonicalFiniteMod B) n
  change bettiLength C (extObj A B (canonicalModule A) (canonicalModule B)) n =
      ((∑ p ∈ Finset.antidiagonal n, (canonicalFiniteMod A).rank p.1 *
        (canonicalFiniteMod B).rank p.2 : ℕ) : ℕ∞) at h
  rw [h]
  simp only [ENat.toNat_natCast,← canonicalBetti_rank]

private theorem trivial_series : PowerSeries.mk (fun n =>
    (canonicalBetti AugAlg.trivial n:ℚ)) = 1 := by
  ext n
  cases n with
  | zero =>
    have h : canonicalBetti AugAlg.trivial 0 = 1 := by
      rw [canonicalBetti_rank]
      change coverRank AugAlg.trivial (canonicalModule AugAlg.trivial) = 1
      rw [coverRank_eq_qdim_of_annihilated]
      · simpa [AugAlg.trivial] using canonical_qdim AugAlg.trivial
      · intro r hr m
        change r ∈ maximalIdeal ℚ at hr
        have hz : r=0 := by simpa [maximalIdeal_eq_bot] using hr
        simp [hz]
    simp [h]
  | succ n =>
    have h : canonicalBetti AugAlg.trivial (n+1) = 0 := by
      unfold canonicalBetti betti bettiLength
      let M : ModuleCat ℚ := canonicalModule AugAlg.trivial
      haveI : Module.Free ℚ M := Module.Free.of_divisionRing ℚ M
      haveI : Module.Projective ℚ M := Module.Projective.of_free
      haveI : CategoryTheory.Projective M := ModuleCat.projective_of_categoryTheory_projective M
      have hZ : IsZero
          (((Tor (ModuleCat ℚ) (n+1)).obj (ModuleCat.of ℚ (ResidueField ℚ))).obj M) :=
        isZero_Tor_succ_of_projective _ _ M n
      haveI := ModuleCat.isZero_iff_subsingleton.mp hZ
      change (Module.length ℚ
        (((Tor (ModuleCat ℚ) (n+1)).obj (ModuleCat.of ℚ (ResidueField ℚ))).obj M)).toNat = 0
      rw [show Module.length ℚ (((Tor (ModuleCat ℚ) (n+1)).obj
        (ModuleCat.of ℚ (ResidueField ℚ))).obj M) = 0 from Module.length_eq_zero]
      rfl
    simp [h]

/-- The formal product is exactly the actual native-Tor generating
series of the constructed algebra, not a numerical proxy. -/
theorem family_series (v : List ℕ) :
    PowerSeries.mk (fun n => (canonicalBetti (AugAlg.family v) n:ℚ)) = productSeries v := by
  induction v with
  | nil => simpa [AugAlg.family,productSeries] using trivial_series
  | cons i v ih =>
    have hs := square_series (2^i) (by positivity)
    push_cast at hs
    rw [show productSeries (i::v) = squareSeries (2^i) * productSeries v from rfl,
      ← hs,← ih]
    ext n
    rw [PowerSeries.coeff_mk,AugAlg.family,canonicalBetti_tensor,PowerSeries.coeff_mul]
    push_cast
    simp [PowerSeries.coeff_mk]

end TruthMines.Results.CanonicalBettiPrefix
