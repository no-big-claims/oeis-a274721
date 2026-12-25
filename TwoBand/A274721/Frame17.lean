import TwoBand.A274721.FieldSetup
import TwoBand.A274721.Main
import TwoBand.A274721.SizedBands
import TwoBand.Height.MetricFlagAssembly
import TwoBand.Height.PacketCoordinates
import TwoBand.Volume.Chebotarev
import TwoBand.Volume.GraphConstruction
import TwoBand.Volume.NeutralSub
import OAI.NumberTheory.Beal.Frobenius
import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Nakayama

/-!
# Bridge 4a · Concrete Cyclotomic Frame, Realization, and Calibrated-Graph Reduction for A274721

Constructs the genuine cyclotomic extension `E = E0 k (ζ_M)`, the concrete `BaseFieldData`
for `E0 k` with true inertia groups, Frobenii, and ramification contact weights matching the
exact logarithmic root discriminant of `E`, the `SymTransferInputs`, the `FiniteFrame` in
the `PacketCoordinates.packet_flag` coordinates with the exact symmetric-power hexagonal
Hermitian metric and balanced unimodular flags, the common `SlotPartition` and stable
`AdmissibleBlock` family on `E`, and the reduction of `HasRealizations17` (and hence the
unconditional OEIS A274721 theorem via `main_of_realizations`) strictly to
`frame.CalibratedGraphs`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721

open scoped BigOperators Classical Matrix Polynomial Real Topology
open Filter NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open TwoBand.Height TwoBand.Volume
open TwoBand.Calibration.Period.Schedule.CorrectedRoute

/-! ## Section 1 · Genuine Cyclotomic Extension `EM k M = E0 k (ζ_M)` -/

section CyclotomicExtension

/-- Explicit primitive `M`-th root of unity `exp(2πi / M)` in `ℂ`. -/
def zetaMC (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

lemma isPrimitiveRoot_zetaMC {M : ℕ} (hM : M ≠ 0) : IsPrimitiveRoot (zetaMC M) M :=
  Complex.isPrimitiveRoot_exp M hM

lemma isIntegral_rat_zetaMC (M : ℕ) : IsIntegral ℚ (zetaMC M) := by
  by_cases hM : M = 0
  · subst hM
    simp only [zetaMC, Nat.cast_zero, div_zero, Complex.exp_zero]
    exact isIntegral_one
  · refine ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 hM, ?_⟩
    simp [(isPrimitiveRoot_zetaMC hM).pow_eq_one]

/-- The cyclotomic join `E₀(k)(ζ_M)` as an intermediate field of `ℂ / ℚ`. -/
def EMSubfield (k M : ℕ) : IntermediateField ℚ ℂ :=
  E0Subfield k ⊔ IntermediateField.adjoin ℚ ({zetaMC M} : Set ℂ)

/-- The concrete Galois number field `E = E₀(k)(ζ_M)` as a `Type` (universe 0). -/
abbrev EM (k M : ℕ) : Type := ↥(EMSubfield k M)

/-- The canonical primitive `M`-th root of unity inside `EM k M`. -/
def zetaEM (k M : ℕ) : EM k M :=
  ⟨zetaMC M, SetLike.le_def.mp le_sup_right
    (IntermediateField.subset_adjoin ℚ ({zetaMC M} : Set ℂ) (Set.mem_singleton _))⟩

@[simp] lemma coe_zetaEM (k M : ℕ) : ((zetaEM k M : EM k M) : ℂ) = zetaMC M := rfl

lemma isPrimitiveRoot_zetaEM (k : ℕ) {M : ℕ} (hM : M ≠ 0) : IsPrimitiveRoot (zetaEM k M) M := by
  have h := isPrimitiveRoot_zetaMC hM
  refine ⟨Subtype.ext (by simpa [coe_zetaEM] using h.pow_eq_one), fun l hl => ?_⟩
  exact h.dvd_of_pow_eq_one l (by simpa [coe_zetaEM] using congrArg Subtype.val hl)

/-- The copy of `E0 k` inside `EM k M`. -/
def E0InEM (k M : ℕ) : IntermediateField ℚ (EM k M) :=
  (E0Subfield k).comap (EMSubfield k M).val

lemma mem_E0InEM_iff {k M : ℕ} {x : EM k M} : x ∈ E0InEM k M ↔ (x : ℂ) ∈ E0Subfield k :=
  Iff.rfl

/-- Canonical `ℚ`-algebra isomorphism identifying `E0InEM k M` with `E0 k`. -/
def E0InEMEquiv (k M : ℕ) : E0InEM k M ≃ₐ[ℚ] E0 k where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, SetLike.le_def.mp le_sup_left y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Canonical field embedding `E0 k →+* EM k M`. -/
def embE0ToEM (k M : ℕ) : E0 k →+* EM k M :=
  (E0InEM k M).val.toRingHom.comp (E0InEMEquiv k M).symm.toAlgHom.toRingHom

@[simp] lemma coe_embE0ToEM (k M : ℕ) (x : E0 k) : ((embE0ToEM k M x : EM k M) : ℂ) = (x : ℂ) := rfl

lemma EMSubfield_eq_adjoin (k M : ℕ) :
    EMSubfield k M = IntermediateField.adjoin ℚ ({Complex.I, zetaC, sqrtMC k, UC k, zetaMC M} : Set ℂ) := by
  unfold EMSubfield E0Subfield
  rw [← IntermediateField.adjoin_union]
  congr 1
  ext x
  simp [or_assoc, or_comm, or_left_comm]

instance instFiniteDimensionalEM (k M : ℕ) : FiniteDimensional ℚ (EM k M) := by
  unfold EM
  rw [EMSubfield_eq_adjoin]
  have hfin : ({Complex.I, zetaC, sqrtMC k, UC k, zetaMC M} : Set ℂ).Finite := by simp
  have : Finite ({Complex.I, zetaC, sqrtMC k, UC k, zetaMC M} : Set ℂ) := hfin.to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact IsIntegral.tower_top (R := ℤ) (A := ℚ)
      ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩
  · exact IsIntegral.tower_top (R := ℤ) (A := ℚ)
      ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, by simp [zetaC_sq_add]⟩
  · exact IsIntegral.tower_top (R := ℤ) (A := ℚ)
      ⟨Polynomial.X ^ 2 - Polynomial.C (M_val k : ℤ), by monicity!, by simp [sqrtMC_sq]⟩
  · exact (IsIntegral.tower_top (R := ℤ) (A := ℚ) (isIntegral_U0 k)).map (E0Subfield k).val
  · exact isIntegral_rat_zetaMC M

instance instNumberFieldEM (k M : ℕ) : NumberField (EM k M) where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalEM k M

lemma E0InEM_sup_adjoin_zetaEM (k M : ℕ) :
    E0InEM k M ⊔ IntermediateField.adjoin ℚ ({zetaEM k M} : Set (EM k M)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S : IntermediateField ℚ ℂ :=
    (E0InEM k M ⊔ IntermediateField.adjoin ℚ ({zetaEM k M} : Set (EM k M))).map
      (EMSubfield k M).val
  have hle : EMSubfield k M ≤ S := by
    unfold EMSubfield
    refine sup_le ?_ ?_
    · intro c hc
      exact ⟨⟨c, SetLike.le_def.mp le_sup_left hc⟩,
        SetLike.le_def.mp (le_sup_left : E0InEM k M ≤ _) hc, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro c hc
      rw [Set.mem_singleton_iff.mp hc]
      exact ⟨zetaEM k M,
        SetLike.le_def.mp le_sup_right
          (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.ext hyx
  rwa [← this]

private lemma splits_X_pow_sub_one_EM (k : ℕ) {M : ℕ} (hM : M ≠ 0) :
    Polynomial.Splits (Polynomial.map (algebraMap ℚ (EM k M)) (Polynomial.X ^ M - 1)) := by
  have hprim := isPrimitiveRoot_zetaEM k hM
  have hmap : Polynomial.map (algebraMap ℚ (EM k M)) (Polynomial.X ^ M - 1) =
      Polynomial.X ^ M - 1 := by simp
  rw [hmap]
  have hmonic : (Polynomial.X ^ M - 1 : (EM k M)[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hM
  rw [Polynomial.splits_iff_card_roots]
  have hdeg : (Polynomial.X ^ M - 1 : (EM k M)[X]).natDegree = M := Polynomial.natDegree_X_pow_sub_C
  rw [hdeg]
  apply le_antisymm
  · exact (Polynomial.card_roots' _).trans hdeg.le
  · let S : Finset (EM k M) := (Finset.range M).image (fun j => zetaEM k M ^ j)
    have hcardS : S.card = M := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact hprim.injOn_pow ha hb hab
    have hsub : S ⊆ (Polynomial.X ^ M - 1 : (EM k M)[X]).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm j M, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    calc M = S.card := hcardS.symm
      _ ≤ (Polynomial.X ^ M - 1 : (EM k M)[X]).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Polynomial.X ^ M - 1 : (EM k M)[X]).roots.card := Multiset.toFinset_card_le _

/-- Polynomial whose splitting field is `EM k M` (works uniformly for all `M`, including `M = 0`). -/
def definingPolyEM (k M : ℕ) : ℚ[X] :=
  definingPoly k * if M = 0 then 1 else Polynomial.X ^ M - 1

private lemma aeval_embE0ToEM_eq_zero {k M : ℕ} {x : E0 k}
    (hx : Polynomial.aeval x (definingPoly k) = 0) :
    Polynomial.aeval (embE0ToEM k M x) (definingPoly k) = 0 := by
  have hcomp : algebraMap ℚ (EM k M) = (embE0ToEM k M).comp (algebraMap ℚ (E0 k)) := by
    ext q; rfl
  rw [Polynomial.aeval_def, hcomp, ← Polynomial.hom_eval₂]
  have h0 : Polynomial.eval₂ (algebraMap ℚ (E0 k)) x (definingPoly k) = 0 := hx
  rw [h0, map_zero]

/-- Splitting field characterization of `EM k M`. -/
theorem isSplittingField_EM (k M : ℕ) :
    Polynomial.IsSplittingField ℚ (EM k M) (definingPolyEM k M) := by
  have hdef_ne : definingPoly k ≠ 0 := definingPoly_ne_zero k
  have hfac_ne : (if M = 0 then (1 : ℚ[X]) else Polynomial.X ^ M - 1) ≠ 0 := by
    split_ifs with hM
    · exact one_ne_zero
    · exact (Polynomial.monic_X_pow_sub_C (1 : ℚ) hM).ne_zero
  have hprod_ne : definingPolyEM k M ≠ 0 := mul_ne_zero hdef_ne hfac_ne
  refine ⟨?_, ?_⟩
  · unfold definingPolyEM
    rw [Polynomial.map_mul]
    refine Polynomial.Splits.mul ?_ ?_
    · have hE0_splits : Polynomial.Splits (Polynomial.map (algebraMap ℚ (E0 k)) (definingPoly k)) :=
        Polynomial.IsSplittingField.splits (E0 k) (definingPoly k)
      have hcomp : algebraMap ℚ (EM k M) = (embE0ToEM k M).comp (algebraMap ℚ (E0 k)) := by
        ext q; rfl
      rw [hcomp, ← Polynomial.map_map]
      exact hE0_splits.map (embE0ToEM k M)
    · split_ifs with hM
      · simp
      · exact splits_X_pow_sub_one_EM k hM
  · have hmem_root : ∀ x ∈ ({embE0ToEM k M (i0 k), embE0ToEM k M (zeta0 k),
        embE0ToEM k M (sM0 k), embE0ToEM k M (U0 k)} : Set (EM k M)),
        x ∈ (definingPolyEM k M).rootSet (EM k M) := by
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne hprod_ne]
      unfold definingPolyEM
      rw [map_mul]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have h0 : Polynomial.aeval x (definingPoly k) = 0 := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact aeval_embE0ToEM_eq_zero (by unfold definingPoly; simp [i0_sq])
        · exact aeval_embE0ToEM_eq_zero (by unfold definingPoly; simp [zeta0_sq_add])
        · exact aeval_embE0ToEM_eq_zero (by unfold definingPoly; simp [sM0_sq])
        · exact aeval_embE0ToEM_eq_zero (by unfold definingPoly; simp [U0_poly_rat])
      rw [h0, zero_mul]
    have hzeta_mem : zetaEM k M ∈ IntermediateField.adjoin ℚ ((definingPolyEM k M).rootSet (EM k M)) := by
      by_cases hM : M = 0
      · subst hM
        have hz1 : zetaEM k 0 = 1 := Subtype.ext (by simp [zetaMC])
        rw [hz1]
        exact IntermediateField.one_mem _
      · apply IntermediateField.subset_adjoin
        rw [Polynomial.mem_rootSet_of_ne hprod_ne]
        unfold definingPolyEM
        rw [ite_eq_right hM, map_mul]
        simp [(isPrimitiveRoot_zetaEM k hM).pow_eq_one]
    have hadj_top : IntermediateField.adjoin ℚ ({embE0ToEM k M (i0 k), embE0ToEM k M (zeta0 k),
        embE0ToEM k M (sM0 k), embE0ToEM k M (U0 k), zetaEM k M} : Set (EM k M)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({embE0ToEM k M (i0 k), embE0ToEM k M (zeta0 k),
          embE0ToEM k M (sM0 k), embE0ToEM k M (U0 k), zetaEM k M} : Set (EM k M))).map
          (EMSubfield k M).val
      have hsub : EMSubfield k M ≤ S := by
        rw [EMSubfield_eq_adjoin, IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · exact ⟨embE0ToEM k M (i0 k), IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨embE0ToEM k M (zeta0 k), IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨embE0ToEM k M (sM0 k), IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨embE0ToEM k M (U0 k), IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zetaEM k M, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub x.2
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have halg : ∀ x ∈ (definingPolyEM k M).rootSet (EM k M), IsAlgebraic ℚ x :=
      fun x _ => Algebra.IsAlgebraic.isAlgebraic x
    apply Algebra.adjoin_eq_top_of_intermediateField halg
    rw [eq_top_iff, ← hadj_top]
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact IntermediateField.subset_adjoin _ _ (hmem_root _ (by simp))
    · exact IntermediateField.subset_adjoin _ _ (hmem_root _ (by simp))
    · exact IntermediateField.subset_adjoin _ _ (hmem_root _ (by simp))
    · exact IntermediateField.subset_adjoin _ _ (hmem_root _ (by simp))
    · exact hzeta_mem

instance instNormalEM (k M : ℕ) : Normal ℚ (EM k M) :=
  letI := isSplittingField_EM k M
  Normal.of_isSplittingField (definingPolyEM k M)

instance instIsGaloisEM (k M : ℕ) : IsGalois ℚ (EM k M) where

instance instIsGaloisE0InEM (k M : ℕ) : IsGalois ℚ (E0InEM k M) := by
  have : Normal ℚ (E0InEM k M) := Normal.of_algEquiv (E0InEMEquiv k M).symm
  exact {}

/-- Conjugating Galois automorphisms along a `ℚ`-algebra equivalence. -/
def galEquivOfAlgEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Algebra ℚ K₁] [Algebra ℚ K₂] (e : K₁ ≃ₐ[ℚ] K₂) :
    Gal(K₁/ℚ) ≃* Gal(K₂/ℚ) where
  toFun g := (e.symm.trans g).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv g := by ext x; simp
  right_inv h := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

lemma isRationalGroup_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsRationalGroup G₁) : IsRationalGroup G₂ := by
  intro g a ha
  have ha' : a.Coprime (orderOf (e.symm g)) := by
    rwa [MulEquiv.orderOf_eq]
  obtain ⟨x, hx⟩ := h (e.symm g) a ha'
  refine ⟨Units.map e.toMonoidHom x, ?_⟩
  have h1 := congrArg e hx
  simp only [map_mul, map_pow, MulEquiv.apply_symm_apply] at h1
  exact h1

theorem isRationalGroup_E0InEM (k M : ℕ) : IsRationalGroup Gal(E0InEM k M / ℚ) :=
  isRationalGroup_of_mulEquiv (galEquivOfAlgEquiv (E0InEMEquiv k M).symm) (isRationalGroup_E0 k)

/-- The discriminant of a number field is invariant under `ℚ`-algebra isomorphisms. -/
theorem discr_eq_of_algEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) :
    NumberField.discr K₁ = NumberField.discr K₂ := by
  let eO : 𝓞 K₁ ≃ₐ[ℤ] 𝓞 K₂ := {
    toFun := fun x => ⟨e x, (x.2).map e.toAlgHom⟩
    invFun := fun y => ⟨e.symm y, (y.2).map e.symm.toAlgHom⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
    commutes' := fun z => Subtype.ext (by
      change e (z : K₁) = (z : K₂)
      exact map_intCast e z)
  }
  let b₁ := RingOfIntegers.basis K₁
  let b₂ := b₁.map eO.toLinearEquiv
  rw [← NumberField.discr_eq_discr K₁ b₁, ← NumberField.discr_eq_discr K₂ b₂]
  unfold Algebra.discr
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b₂, Module.Basis.map_apply,
    AlgEquiv.coe_toLinearEquiv, ← map_mul]
  exact (Algebra.trace_eq_of_algEquiv eO (b₁ i * b₁ j)).symm

lemma discr_E0InEM (k M : ℕ) : NumberField.discr (E0InEM k M) = NumberField.discr (E0 k) :=
  discr_eq_of_algEquiv (E0InEMEquiv k M)

/-- Chebotarev theorem for `EM k M` whenever `M` is a prime not dividing `discr (E0 k)`. -/
def chebotarev_EM (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    ChebotarevResult (EM k M) :=
  chebotarev_of_cyclotomic_join (EM k M) (E0InEM k M) (isRationalGroup_E0InEM k M) hM
    (by rwa [discr_E0InEM]) (isPrimitiveRoot_zetaEM k hM.ne_zero) (E0InEM_sup_adjoin_zetaEM k M)

/-- Growing calibrated packet comparison for `EM k M`. -/
theorem packetComparison_EM (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    HasPacketComparison (EM k M) :=
  sized_bands_cyclotomic (EM k M) (E0InEM k M) (isRationalGroup_E0InEM k M) hM
    (by rwa [discr_E0InEM]) (isPrimitiveRoot_zetaEM k hM.ne_zero) (E0InEM_sup_adjoin_zetaEM k M)

/-- Cyclotomic subfield `ℚ(ζ_M)` inside `EM k M`. -/
def cycInEM (k M : ℕ) : IntermediateField ℚ (EM k M) :=
  IntermediateField.adjoin ℚ ({zetaEM k M} : Set (EM k M))

lemma isCyclotomicExtension_cycInEM (k : ℕ) {M : ℕ} (hM : M.Prime) :
    IsCyclotomicExtension {M} ℚ (cycInEM k M) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have hζ := isPrimitiveRoot_zetaEM k hM.ne_zero
  let ζM : cycInEM k M :=
    ⟨zetaEM k M, IntermediateField.subset_adjoin ℚ ({zetaEM k M} : Set (EM k M)) (Set.mem_singleton _)⟩
  have hζM : IsPrimitiveRoot ζM M :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨fun n hn _ => ⟨ζM, by rwa [Set.mem_singleton_iff.mp hn]⟩, ?_⟩
  have hinv : ∀ y ∈ Algebra.adjoin ℚ ({zetaEM k M} : Set (EM k M)),
      y⁻¹ ∈ Algebra.adjoin ℚ ({zetaEM k M} : Set (EM k M)) := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, inv_zero]; exact Subalgebra.zero_mem _
    · let A := Algebra.adjoin ℚ ({zetaEM k M} : Set (EM k M))
      let f : A →ₗ[ℚ] A := LinearMap.mulLeft ℚ (⟨y, hy⟩ : A)
      have hfinj : Function.Injective f := fun a b hab =>
        Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab))
      have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfinj
      obtain ⟨z, hz⟩ := hfsurj 1
      have hzeq : y⁻¹ = (z : EM k M) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hz)
      rw [hzeq]; exact z.2
  have hsub_eq : (cycInEM k M).toSubalgebra = Algebra.adjoin ℚ ({zetaEM k M} : Set (EM k M)) :=
    IntermediateField.adjoin_eq_algebra_adjoin ℚ {zetaEM k M} hinv
  rw [eq_top_iff]
  intro x _
  have hx_adj : (x : EM k M) ∈ Algebra.adjoin ℚ ({zetaEM k M} : Set (EM k M)) := hsub_eq ▸ x.2
  have hmap : ∀ y ∈ Algebra.adjoin ℚ ({zetaEM k M} : Set (EM k M)),
      ∃ z ∈ Algebra.adjoin ℚ {b : cycInEM k M | ∃ n ∈ ({M} : Set ℕ), n ≠ 0 ∧ b ^ n = 1},
        (z : EM k M) = y := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨ζM, Algebra.subset_adjoin ⟨M, Set.mem_singleton _, hM.ne_zero, hζM.pow_eq_one⟩, rfl⟩
    · intro r
      exact ⟨algebraMap ℚ (cycInEM k M) r, Subalgebra.algebraMap_mem _ r, rfl⟩
    · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      exact ⟨z₁ + z₂, Subalgebra.add_mem _ hz₁ hz₂, rfl⟩
    · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
      exact ⟨z₁ * z₂, Subalgebra.mul_mem _ hz₁ hz₂, rfl⟩
  obtain ⟨z, hz, hzx⟩ := hmap x.1 hx_adj
  have : z = x := Subtype.ext hzx
  rwa [← this]

lemma discr_cycInEM (k : ℕ) {M : ℕ} (hM : M.Prime) :
    NumberField.discr (cycInEM k M) = (-1 : ℤ) ^ ((M - 1) / 2) * (M : ℤ) ^ (M - 2) := by
  have : Fact M.Prime := ⟨hM⟩
  have : IsCyclotomicExtension {M} ℚ (cycInEM k M) := isCyclotomicExtension_cycInEM k hM
  exact IsCyclotomicExtension.Rat.discr_prime M (cycInEM k M)

lemma finrank_cycInEM (k : ℕ) {M : ℕ} (hM : M.Prime) :
    Module.finrank ℚ (cycInEM k M) = M - 1 := by
  have : Fact M.Prime := ⟨hM⟩
  have : IsCyclotomicExtension {M} ℚ (cycInEM k M) := isCyclotomicExtension_cycInEM k hM
  rw [IsCyclotomicExtension.finrank (cycInEM k M) (Polynomial.cyclotomic.irreducible_rat hM.pos),
    Nat.totient_prime hM]

lemma isCoprime_discr_E0_cyc (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    IsCoprime (NumberField.discr (E0InEM k M)) (NumberField.discr (cycInEM k M)) := by
  rw [discr_E0InEM, discr_cycInEM k hM]
  refine IsCoprime.mul_right ?_ ?_
  · exact IsCoprime.pow_right (IsCoprime.neg_right isCoprime_one_right)
  · refine IsCoprime.pow_right ?_
    exact ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hM)).mpr h_unram).symm

/-- Exact discriminant formula for `EM k M = E0 k (ζ_M)` when `M ∤ discr (E0 k)`. -/
theorem natAbs_discr_EM (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    (NumberField.discr (EM k M)).natAbs =
      (NumberField.discr (E0 k)).natAbs ^ (M - 1) *
        M ^ ((M - 2) * Module.finrank ℚ (E0 k)) := by
  have hcop := isCoprime_discr_E0_cyc k hM h_unram
  have hld : (E0InEM k M).LinearDisjoint (cycInEM k M) :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (EM k M) (E0InEM k M) (cycInEM k M) hcop
  have hsup : E0InEM k M ⊔ cycInEM k M = ⊤ := E0InEM_sup_adjoin_zetaEM k M
  have hcop_diff : IsCoprime
      ((differentIdeal ℤ (𝓞 (E0InEM k M))).map (algebraMap (𝓞 (E0InEM k M)) (𝓞 (EM k M))))
      ((differentIdeal ℤ (𝓞 (cycInEM k M))).map (algebraMap (𝓞 (cycInEM k M)) (𝓞 (EM k M)))) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : ((NumberField.discr (E0InEM k M) : ℤ) : 𝓞 (EM k M)) ∈
        (differentIdeal ℤ (𝓞 (E0InEM k M))).map (algebraMap (𝓞 (E0InEM k M)) (𝓞 (EM k M))) := by
      have hm := NumberField.discr_mem_differentIdeal (K := E0InEM k M) (𝒪 := 𝓞 (E0InEM k M))
      have hmem := Ideal.mem_map_of_mem (algebraMap (𝓞 (E0InEM k M)) (𝓞 (EM k M))) hm
      simpa only [map_intCast] using hmem
    have h2 : ((NumberField.discr (cycInEM k M) : ℤ) : 𝓞 (EM k M)) ∈
        (differentIdeal ℤ (𝓞 (cycInEM k M))).map (algebraMap (𝓞 (cycInEM k M)) (𝓞 (EM k M))) := by
      have hm := NumberField.discr_mem_differentIdeal (K := cycInEM k M) (𝒪 := 𝓞 (cycInEM k M))
      have hmem := Ideal.mem_map_of_mem (algebraMap (𝓞 (cycInEM k M)) (𝓞 (EM k M))) hm
      simpa only [map_intCast] using hmem
    have hone : (1 : 𝓞 (EM k M)) =
        (a : 𝓞 (EM k M)) * (NumberField.discr (E0InEM k M) : 𝓞 (EM k M)) +
        (b : 𝓞 (EM k M)) * (NumberField.discr (cycInEM k M) : 𝓞 (EM k M)) := by
      exact_mod_cast hab.symm
    rw [hone]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hmain := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow
    (EM k M) (E0InEM k M) (cycInEM k M) hld hsup hcop_diff
  have hfr0 : Module.finrank ℚ (E0InEM k M) = Module.finrank ℚ (E0 k) :=
    (E0InEMEquiv k M).toLinearEquiv.finrank_eq
  have hcyc_abs : (NumberField.discr (cycInEM k M)).natAbs = M ^ (M - 2) := by
    rw [discr_cycInEM k hM, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hmain, discr_E0InEM, finrank_cycInEM k hM, hfr0, hcyc_abs, ← pow_mul]

/-- Exact degree formula `[EM k M : ℚ] = [E0 k : ℚ] * (M - 1)` when `M ∤ discr (E0 k)`. -/
theorem finrank_EM (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    Module.finrank ℚ (EM k M) = Module.finrank ℚ (E0 k) * (M - 1) := by
  have hcop := isCoprime_discr_E0_cyc k hM h_unram
  have hld : (E0InEM k M).LinearDisjoint (cycInEM k M) :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (EM k M) (E0InEM k M) (cycInEM k M) hcop
  have hsup : E0InEM k M ⊔ cycInEM k M = ⊤ := E0InEM_sup_adjoin_zetaEM k M
  have hfr0 : Module.finrank ℚ (E0InEM k M) = Module.finrank ℚ (E0 k) :=
    (E0InEMEquiv k M).toLinearEquiv.finrank_eq
  have hrel : Module.finrank (cycInEM k M) (EM k M) = Module.finrank ℚ (E0InEM k M) :=
    hld.finrank_right_eq_finrank hsup
  rw [← Module.finrank_mul_finrank ℚ (cycInEM k M) (EM k M), hrel, hfr0, finrank_cycInEM k hM,
    mul_comm]

/-- Exact logarithmic root discriminant of `EM k M`. -/
theorem logRootDiscr_EM (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    Real.log |(NumberField.discr (EM k M) : ℝ)| / (Module.finrank ℚ (EM k M) : ℝ) =
      Real.log |(NumberField.discr (E0 k) : ℝ)| / (Module.finrank ℚ (E0 k) : ℝ) +
        ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
  have he0_pos : (0 : ℝ) < Module.finrank ℚ (E0 k) := Nat.cast_pos.mpr Module.finrank_pos
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
    have := hM.two_le; exact Nat.cast_pos.mpr (by omega)
  have hd0_ne : ((NumberField.discr (E0 k)).natAbs : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero (E0 k)))
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne_zero
  have habs_EM : |(NumberField.discr (EM k M) : ℝ)| = ((NumberField.discr (EM k M)).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have habs_E0 : |(NumberField.discr (E0 k) : ℝ)| = ((NumberField.discr (E0 k)).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs_EM, habs_E0, natAbs_discr_EM k hM h_unram, finrank_EM k hM h_unram]
  push_cast
  rw [Real.log_mul (pow_ne_zero _ hd0_ne) (pow_ne_zero _ hM_ne), Real.log_pow, Real.log_pow]
  push_cast
  field_simp [he0_pos.ne', hM1_pos.ne']

/-- Canonical Galois group isomorphism `Gal(EM k M / ℚ) ≃* Gal(E0 k / ℚ) × (ZMod M)ˣ`. -/
def galEMEquiv (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k)) :
    Gal(EM k M / ℚ) ≃* Gal(E0 k / ℚ) × (ZMod M)ˣ := by
  haveI : NeZero M := ⟨hM.ne_zero⟩
  haveI : Fact M.Prime := ⟨hM⟩
  let hζ := isPrimitiveRoot_zetaEM k hM.ne_zero
  let rE0 : Gal(EM k M / ℚ) →* Gal(E0 k / ℚ) :=
    (galEquivOfAlgEquiv (E0InEMEquiv k M)).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (E0InEM k M))
  let Φ : Gal(EM k M / ℚ) →* Gal(E0 k / ℚ) × (ZMod M)ˣ :=
    rE0.prod (IsPrimitiveRoot.autToPow ℚ hζ)
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker, Prod.ext_iff] at hg
    have hg_E0 : g ∈ (E0InEM k M).fixingSubgroup := by
      have h1 : AlgEquiv.restrictNormalHom (E0InEM k M) g = 1 := by
        apply (galEquivOfAlgEquiv (E0InEMEquiv k M)).injective
        rw [map_one]
        exact hg.1
      intro x
      have hcomm := AlgEquiv.restrictNormal_commutes g (E0InEM k M) x
      change g.restrictNormal (E0InEM k M) = 1 at h1
      rw [h1, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    have hg_ζ : g (zetaEM k M) = zetaEM k M := by
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ g
      have h2 : IsPrimitiveRoot.autToPow ℚ hζ g = 1 := hg.2
      rw [h2, Units.val_one, ZMod.val_one, pow_one] at hspec
      exact hspec.symm
    have hginv_ζ : g⁻¹ (zetaEM k M) = zetaEM k M := by
      calc g⁻¹ (zetaEM k M) = g⁻¹ (g (zetaEM k M)) := by rw [hg_ζ]
        _ = (g⁻¹ * g) (zetaEM k M) := (AlgEquiv.mul_apply g⁻¹ g _).symm
        _ = zetaEM k M := by simp
    have hzpow : ∀ n : ℤ, (g ^ n) (zetaEM k M) = zetaEM k M := fun n => by
      induction n with
      | zero => simp
      | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hg_ζ, ih]
      | pred m ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hginv_ζ, ih]
    have hg_cyc : g ∈ (cycInEM k M).fixingSubgroup := by
      intro x
      have hle : cycInEM k M ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [cycInEM, IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        intro ⟨h, hh⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        exact hzpow n
      exact (hle x.2) ⟨g, Subgroup.mem_zpowers g⟩
    have hg_top : g ∈ (⊤ : IntermediateField ℚ (EM k M)).fixingSubgroup := by
      rw [← E0InEM_sup_adjoin_zetaEM k M, IntermediateField.fixingSubgroup_sup]
      exact ⟨hg_E0, hg_cyc⟩
    ext x
    exact congrArg Subtype.val (hg_top ⟨x, trivial⟩)
  have hΦ_bij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units_eq_totient M, Nat.totient_prime hM,
      ← Nat.card_eq_fintype_card (α := Gal(E0 k / ℚ)),
      ← Nat.card_eq_fintype_card (α := Gal(EM k M / ℚ)),
      IsGalois.card_aut_eq_finrank ℚ (E0 k),
      IsGalois.card_aut_eq_finrank ℚ (EM k M),
      finrank_EM k hM h_unram]
  exact MulEquiv.ofBijective Φ hΦ_bij

lemma galEMEquiv_fst_apply (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k))
    (g : Gal(EM k M / ℚ)) (x : E0 k) :
    embE0ToEM k M ((galEMEquiv k hM h_unram g).1 x) = g (embE0ToEM k M x) := by
  have hcomm := AlgEquiv.restrictNormal_commutes g (E0InEM k M) ((E0InEMEquiv k M).symm x)
  change embE0ToEM k M ((E0InEMEquiv k M) ((g.restrictNormal (E0InEM k M)) ((E0InEMEquiv k M).symm x))) = _
  dsimp only [embE0ToEM]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact hcomm

end CyclotomicExtension

/-! ## Section 2 · Concrete `BaseFieldData` for `E0 k` and Exact `D_E` Identity -/

section BaseFieldSection

open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

/-- Decomposition subgroup of a finite place `v` in `Gal(K/ℚ)`. -/
def decompSubgroup (v : FinPlace K) : Subgroup Gal(K/ℚ) where
  carrier := {σ | v.comap σ.toRingHom = v}
  mul_mem' {σ τ} hσ hτ := by
    change v.comap (σ.toRingHom.comp τ.toRingHom) = v
    rw [FinPlace.comap_comp, hσ, hτ]
  one_mem' := by
    change v.comap (RingHom.id K) = v
    exact FinPlace.comap_id v
  inv_mem' {σ} hσ := by
    change v.comap σ.symm.toRingHom = v
    have h := congrArg (FinPlace.comap σ.symm.toRingHom) hσ.symm
    rw [← FinPlace.comap_comp] at h
    have hcomp : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K := by
      ext x; simp
    rw [hcomp, FinPlace.comap_id] at h
    exact h

lemma abv_apply_of_mem_decompSubgroup {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ decompSubgroup v) (x : K) : v.abv (σ x) = v.abv x := by
  have h1 : (v.comap σ.toRingHom).abv x = v.abv (σ x) := FinPlace.abv_comap σ.toRingHom v x
  rw [← h1, hσ]

lemma mem_asIdeal_smul_iff_of_mem_decompSubgroup {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ decompSubgroup v) (x : 𝓞 K) :
    σ • x ∈ v.asIdeal ↔ x ∈ v.asIdeal := by
  rw [← v.abv_lt_one_iff, ← v.abv_lt_one_iff]
  change v.abv (σ (x : K)) < 1 ↔ v.abv (x : K) < 1
  rw [abv_apply_of_mem_decompSubgroup hσ]

/-- Helper: any automorphism moving integers by `< 1` at `v` lies in `decompSubgroup v`. -/
private lemma mem_decompSubgroup_of_abv_sub_lt_one {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : ∀ x : 𝓞 K, v.abv (σ x - x) < 1) : σ ∈ decompSubgroup v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.ext
  intro y
  rw [FinPlace.mem_comap_asIdeal, ← v.abv_lt_one_iff, ← v.abv_lt_one_iff]
  change v.abv (σ y) < 1 ↔ v.abv y < 1
  have hdiff : v.abv (σ y - y) < 1 := hσ y
  constructor
  · intro hlt
    have hy_eq : (y : K) = σ y + (-(σ y - y)) := by ring
    rw [hy_eq]
    refine (v.isNonarchimedean _ _).trans_lt ?_
    rw [map_neg_eq_map]
    exact max_lt hlt hdiff
  · intro hlt
    have hsy_eq : σ (y : K) = (σ y - y) + y := by ring
    rw [hsy_eq]
    exact (v.isNonarchimedean _ _).trans_lt (max_lt hdiff hlt)

/-- Inertia subgroup of a finite place `v` in `Gal(K/ℚ)`. -/
def inertiaSubgroup (v : FinPlace K) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x : 𝓞 K, v.abv (σ x - x) < 1}
  mul_mem' {σ τ} hσ hτ x := by
    have hσ_decomp : σ ∈ decompSubgroup v := mem_decompSubgroup_of_abv_sub_lt_one hσ
    have hrewrite : (σ * τ) (x : K) - x = σ (τ x - x) + (σ x - x) := by
      simp [AlgEquiv.mul_apply, map_sub]
    rw [hrewrite]
    refine (v.isNonarchimedean _ _).trans_lt (max_lt ?_ (hσ x))
    rw [abv_apply_of_mem_decompSubgroup hσ_decomp]
    exact hτ x
  one_mem' x := by simp
  inv_mem' {σ} hσ x := by
    have hσ_decomp : σ ∈ decompSubgroup v := mem_decompSubgroup_of_abv_sub_lt_one hσ
    have hinv_eq : v.abv (σ⁻¹ (x : K) - x) = v.abv (σ (σ⁻¹ (x : K) - x)) :=
      (abv_apply_of_mem_decompSubgroup hσ_decomp _).symm
    rw [hinv_eq, map_sub]
    have hcancel : σ (σ⁻¹ (x : K)) = x := σ.apply_symm_apply x
    rw [hcancel, ← neg_sub, map_neg_eq_map]
    exact hσ x

lemma inertiaSubgroup_le_decompSubgroup (v : FinPlace K) :
    inertiaSubgroup v ≤ decompSubgroup v :=
  fun _ hσ => mem_decompSubgroup_of_abv_sub_lt_one hσ

lemma abv_apply_of_mem_inertiaSubgroup {v : FinPlace K} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ inertiaSubgroup v) (x : K) : v.abv (σ x) = v.abv x :=
  abv_apply_of_mem_decompSubgroup (inertiaSubgroup_le_decompSubgroup v hσ) x

private lemma charP_of_prime_cast_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} (hp : p.Prime) (h0 : (p : R) = 0) : CharP R p := by
  constructor
  intro n
  constructor
  · intro hn
    by_contra hndvd
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez := Nat.gcd_eq_gcd_ab n p
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : R) = 0 := by
      have hc := congrArg (Int.cast (R := R)) hbez
      push_cast at hc
      rw [hn, h0] at hc
      simp at hc
    exact one_ne_zero h1
  · rintro ⟨m, rfl⟩
    push_cast
    rw [h0, zero_mul]

/-- The residue field `𝓞 K ⧸ v.asIdeal` has characteristic `v.resPrime.val`. -/
lemma charP_residueField (v : FinPlace K) : CharP (𝓞 K ⧸ v.asIdeal) v.resPrime.val := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine charP_of_prime_cast_eq_zero v.resPrime.property ?_
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
  exact v.resPrime_mem

/-- The residue field `𝓞 K ⧸ v.asIdeal` is finite of cardinality `p ^ v.f`. -/
lemma natCard_residueField (v : FinPlace K) :
    Nat.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := by
  have h1 : Ideal.absNorm v.asIdeal = Submodule.cardQuot v.asIdeal := Ideal.absNorm_apply _
  rw [← v.absNorm_eq, h1]
  rfl

lemma finite_residueField (v : FinPlace K) : Finite (𝓞 K ⧸ v.asIdeal) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_residueField]
  exact pow_ne_zero _ v.resPrime.property.ne_zero

/-- For a Galois number field `K / ℚ`, the decomposition subgroup has order `v.e * v.f`. -/
lemma natCard_decompSubgroup [IsGalois ℚ K] (v : FinPlace K) :
    Nat.card (decompSubgroup v) = v.e * v.f := by
  set p := v.resPrime.val
  have : Fact p.Prime := ⟨v.resPrime.property⟩
  have hG_gal : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  -- `Gal(K/ℚ)` acts transitively on `pPlaces K p` via `(σ, w) ↦ w.comap σ.symm.toRingHom`
  have hact_mem : ∀ (σ : Gal(K/ℚ)) (w : FinPlace K), w ∈ pPlaces K p →
      w.comap σ.symm.toRingHom ∈ pPlaces K p := fun σ w hw => by
    rw [mem_pPlaces] at hw ⊢
    rw [FinPlace.resPrime_comap]
    exact hw
  have htrans : ∀ w ∈ pPlaces K p, ∃ σ : Gal(K/ℚ), v.comap σ.symm.toRingHom = w := by
    intro w hw
    have hw_p : w.resPrime.val = p := mem_pPlaces.mp hw
    have hv_under : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := v.under_int
    have hw_under : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
      rw [w.under_int, hw_p]
    have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv_under.symm⟩
    have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hw_under.symm⟩
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
      v.asIdeal w.asIdeal Gal(K/ℚ)
    refine ⟨σ, ?_⟩
    apply IsDedekindDomain.HeightOneSpectrum.ext
    apply Ideal.ext
    intro x
    rw [FinPlace.mem_comap_asIdeal, ← hσ]
    have hsmul_eq : σ • v.asIdeal = Ideal.map (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) v.asIdeal := rfl
    rw [hsmul_eq]
    constructor
    · intro hx
      have h1 := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) hx
      have hcancel : MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ
          (RingOfIntegers.mapRingHom σ.symm.toRingHom x) = x := by
        apply Subtype.ext
        exact σ.apply_symm_apply (x : K)
      rwa [hcancel] at h1
    · intro hx
      have hle : Ideal.map (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) v.asIdeal ≤
          Ideal.comap (RingOfIntegers.mapRingHom σ.symm.toRingHom) v.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        change RingOfIntegers.mapRingHom σ.symm.toRingHom
          (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ y) ∈ v.asIdeal
        have hcancel : RingOfIntegers.mapRingHom σ.symm.toRingHom
            (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ y) = y := by
          apply Subtype.ext
          exact σ.symm_apply_apply (y : K)
        rwa [hcancel]
      exact hle hx
  -- Count via fibers of `φ : Gal(K/ℚ) → pPlaces K p`, `σ ↦ v.comap σ.symm.toRingHom`
  let φ : Gal(K/ℚ) → FinPlace K := fun σ => v.comap σ.symm.toRingHom
  have hfiber_card : ∀ w ∈ pPlaces K p,
      ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card =
        Nat.card (decompSubgroup v) := by
    intro w hw
    obtain ⟨σ₀, hσ₀⟩ := htrans w hw
    have hbij : ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card =
        ((Finset.univ : Finset Gal(K/ℚ)).filter (fun τ => τ ∈ decompSubgroup v)).card := by
      refine Finset.card_bij (fun σ _ => σ⁻¹ * σ₀) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        change v.comap (σ⁻¹ * σ₀).toRingHom = v
        have hcomp : (σ⁻¹ * σ₀).toRingHom = σ.symm.toRingHom.comp σ₀.toRingHom := rfl
        rw [hcomp, FinPlace.comap_comp]
        change (φ σ).comap σ₀.toRingHom = v
        rw [hσ, ← hσ₀, ← FinPlace.comap_comp]
        have hid : σ₀.symm.toRingHom.comp σ₀.toRingHom = RingHom.id K := by ext x; simp
        rw [hid, FinPlace.comap_id]
      · intro σ₁ _ σ₂ _ h
        have h' := mul_right_cancel h
        exact inv_injective h'
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨σ₀ * τ⁻¹, ?_, by group⟩
        change v.comap (σ₀ * τ⁻¹).symm.toRingHom = w
        have hcomp : (σ₀ * τ⁻¹).symm.toRingHom = τ.toRingHom.comp σ₀.symm.toRingHom := by
          ext x
          change (σ₀ * τ⁻¹)⁻¹ x = (τ * σ₀⁻¹) x
          rw [mul_inv_rev, inv_inv]
        rw [hcomp, FinPlace.comap_comp, hτ]
        exact hσ₀
    rw [hbij, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hsum_gal : Fintype.card Gal(K/ℚ) = (pPlaces K p).card * Nat.card (decompSubgroup v) := by
    have hpart : (Finset.univ : Finset Gal(K/ℚ)).card =
        ∑ w ∈ pPlaces K p, ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨φ σ, hact_mem σ v (mem_pPlaces.mpr rfl), rfl⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    calc Fintype.card Gal(K/ℚ) = (Finset.univ : Finset Gal(K/ℚ)).card := rfl
      _ = ∑ w ∈ pPlaces K p, ((Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => φ σ = w)).card := hpart
      _ = ∑ _w ∈ pPlaces K p, Nat.card (decompSubgroup v) := Finset.sum_congr rfl hfiber_card
      _ = (pPlaces K p).card * Nat.card (decompSubgroup v) := by simp
  have hdeg_eq : ∀ w ∈ pPlaces K p, w.deg = v.deg := by
    intro w hw
    obtain ⟨σ, rfl⟩ := htrans w hw
    have h1 := Place.deg_smul σ v.place
    have h2 : σ • v.place = (v.comap σ.symm.toRingHom).place := rfl
    rw [h2] at h1
    simpa [Place.deg_fin] using h1
  have hsum_deg : Module.finrank ℚ K = (pPlaces K p).card * v.deg := by
    have hsum1 : ∑ w ∈ pPlaces K p, w.place.weight = 1 := sum_weight_pPlaces p
    have hfin_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    have hreal : ((pPlaces K p).card * v.deg : ℝ) = (Module.finrank ℚ K : ℝ) := by
      have h2 : ∑ w ∈ pPlaces K p, (w.deg : ℝ) / (Module.finrank ℚ K : ℝ) = 1 := by
        simpa [Place.weight, Place.deg_fin] using hsum1
      rw [← Finset.sum_div, div_eq_one_iff_eq hfin_pos.ne'] at h2
      calc ((pPlaces K p).card * v.deg : ℝ)
          = ∑ _w ∈ pPlaces K p, (v.deg : ℝ) := by simp
        _ = ∑ w ∈ pPlaces K p, (w.deg : ℝ) :=
            Finset.sum_congr rfl fun w hw => by rw [hdeg_eq w hw]
        _ = (Module.finrank ℚ K : ℝ) := h2
    exact_mod_cast hreal.symm
  have hgal_eq : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hpos : 0 < (pPlaces K p).card := Finset.Nonempty.card_pos (pPlaces_nonempty K p)
  have hmul : (pPlaces K p).card * Nat.card (decompSubgroup v) = (pPlaces K p).card * v.deg := by
    rw [← hsum_gal, hgal_eq, hsum_deg]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- For a Galois number field `K / ℚ` and finite place `v`, `|inertiaSubgroup v| = v.e`,
and in the inertia fixed field `L₀`, `v` is totally ramified over `v₀` with `v₀.e = 1` and `v.relF = 1`. -/
lemma inertia_ramification_facts [IsGalois ℚ K] (v : FinPlace K) :
    let L₀ := IntermediateField.fixedField (inertiaSubgroup v)
    letI : NumberField L₀ := {}
    let v₀ := v.comap (algebraMap L₀ K)
    Nat.card (inertiaSubgroup v) = v.e ∧
      v.relF (algebraMap L₀ K) = 1 ∧
      v.relE (algebraMap L₀ K) = v.e ∧
      v₀.e = 1 ∧
      (∀ w : FinPlace K, w.comap (algebraMap L₀ K) = v₀ → w = v) ∧
      (∀ x : 𝓞 K, ∃ a : 𝓞 L₀, x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal) := by
  intro L₀ v₀
  set I := inertiaSubgroup v
  set p := v.resPrime.val
  have hp : p.Prime := v.resPrime.property
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : v₀.asIdeal.IsMaximal := v₀.isMaximal
  -- Establish `Algebra (𝓞 L₀) (𝓞 K)` and Galois action of `Gal(K/L₀)`
  let : Algebra (𝓞 L₀) (𝓞 K) := (RingOfIntegers.mapRingHom (algebraMap L₀ K)).toAlgebra
  have : IsScalarTower ℤ (𝓞 L₀) (𝓞 K) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have : IsScalarTower (𝓞 L₀) L₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L₀) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (𝓞 L₀) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.IsIntegral (𝓞 L₀) (𝓞 K) := Algebra.IsIntegral.of_finite (𝓞 L₀) (𝓞 K)
  have : SMulDistribClass Gal(K/L₀) (𝓞 K) K := ⟨fun σ a x => by
    change σ ((a : K) * x) = σ (a : K) * σ x
    exact map_mul σ _ _⟩
  have : IsGaloisGroup Gal(K/L₀) (𝓞 L₀) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/L₀) (𝓞 L₀) (𝓞 K) L₀ K
  -- Every `σ : Gal(K/L₀)` restricts to an element of `I = inertiaSubgroup v`
  let toGalQ : Gal(K/L₀) →* Gal(K/ℚ) := {
    toFun := fun σ => {
      toRingEquiv := σ.toRingEquiv
      commutes' := fun q => σ.commutes (algebraMap ℚ L₀ q)
    }
    map_one' := by ext x; rfl
    map_mul' := fun σ τ => by ext x; rfl
  }
  have htoGalQ_mem : ∀ σ : Gal(K/L₀), toGalQ σ ∈ I := fun σ => by
    have hfix : toGalQ σ ∈ L₀.fixingSubgroup := fun x => σ.commutes x
    rwa [IntermediateField.fixingSubgroup_fixedField] at hfix
  have htoGalQ_abv : ∀ (σ : Gal(K/L₀)) (x : 𝓞 K), v.abv (σ x - x) < 1 := fun σ x =>
    htoGalQ_mem σ x
  -- Step 1: `v` is the unique prime of `K` above `v₀`
  have huniq : ∀ w : FinPlace K, w.comap (algebraMap L₀ K) = v₀ → w = v := by
    intro w hw
    have : v.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr rfl
    have : w.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr hw
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v₀.asIdeal v.asIdeal w.asIdeal Gal(K/L₀)
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [← hσ]
    apply Ideal.ext
    intro x
    have hmem : ∀ y : 𝓞 K, σ • y ∈ v.asIdeal ↔ y ∈ v.asIdeal := fun y =>
      mem_asIdeal_smul_iff_of_mem_decompSubgroup
        (inertiaSubgroup_le_decompSubgroup v (htoGalQ_mem σ)) y
    have hsmul_eq : σ • v.asIdeal =
        Ideal.map (MulSemiringAction.toRingHom Gal(K/L₀) (𝓞 K) σ) v.asIdeal := rfl
    rw [hsmul_eq]
    constructor
    · intro hx
      have hle : Ideal.map (MulSemiringAction.toRingHom Gal(K/L₀) (𝓞 K) σ) v.asIdeal ≤ v.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        exact (hmem y).mpr hy
      exact hle hx
    · intro hx
      have h1 := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom Gal(K/L₀) (𝓞 K) σ)
        ((hmem (σ⁻¹ • x)).mp (by rwa [smul_inv_smul]))
      simpa using h1
  -- Step 2: `v.relF (algebraMap L₀ K) = 1` and residue-field surjectivity
  have hrelF_and_surj : v.relF (algebraMap L₀ K) = 1 ∧
      ∀ x : 𝓞 K, ∃ a : 𝓞 L₀, x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal := by
    have : CharP (𝓞 K ⧸ v.asIdeal) p := charP_residueField v
    have : CharP (𝓞 L₀ ⧸ v₀.asIdeal) p := by
      have hp0 : v₀.resPrime.val = p :=
        congrArg Subtype.val (FinPlace.resPrime_comap (algebraMap L₀ K) v)
      rw [← hp0]
      exact charP_residueField v₀
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let : Field (𝓞 L₀ ⧸ v₀.asIdeal) := Ideal.Quotient.field v₀.asIdeal
    have : Finite (𝓞 L₀ ⧸ v₀.asIdeal) := finite_residueField v₀
    have : v.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr rfl
    -- The residue field map `ι : 𝓞 L₀ ⧸ v₀ →+* 𝓞 K ⧸ v`
    let ι : (𝓞 L₀ ⧸ v₀.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
      Ideal.quotientMap v.asIdeal (algebraMap (𝓞 L₀) (𝓞 K)) (le_of_eq rfl)
    have hι_surj : Function.Surjective ι := by
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      -- Form `P(X) = ∏_{σ : Gal(K/L₀)} (X - σ x)` in `K[X]`, whose coefficients lie in `L₀ ∩ 𝓞 K = 𝓞 L₀`
      let P_OK : Polynomial (𝓞 K) :=
        ∏ σ : Gal(K/L₀), (Polynomial.X - Polynomial.C (σ • x))
      -- Every coefficient of `P_OK` is fixed by `Gal(K/L₀)`, hence lies in `L₀`, hence in `𝓞 L₀`
      have hcoeff_mem : ∀ j : ℕ, (P_OK.coeff j : K) ∈ L₀ := by
        intro j
        have hfix : ∀ τ : Gal(K/L₀), τ (P_OK.coeff j : K) = (P_OK.coeff j : K) := by
          intro τ
          have hPmap : P_OK.map (RingOfIntegers.mapRingHom τ.toRingHom) = P_OK := by
            simp only [P_OK, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C]
            refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
            congr 2
          have hc := congrArg (fun f => f.coeff j) hPmap
          rw [Polynomial.coeff_map] at hc
          exact congrArg Subtype.val hc
        -- Use `fixedField` characterization via `L₀ = fixedField I`
        intro ⟨g, hg⟩
        have hg_fix : g ∈ L₀.fixingSubgroup := by
          rwa [IntermediateField.fixingSubgroup_fixedField]
        let τ : Gal(K/L₀) := IntermediateField.fixingSubgroupEquiv L₀ ⟨g, hg_fix⟩
        exact hfix τ
      let coeffOL0 : ℕ → 𝓞 L₀ := fun j =>
        ⟨⟨(P_OK.coeff j : K), hcoeff_mem j⟩,
          IsIntegral.tower_bot (algebraMap L₀ K).injective (by
            change IsIntegral ℤ ((P_OK.coeff j : 𝓞 K) : K)
            exact (P_OK.coeff j).2)⟩
      let P_OL0 : Polynomial (𝓞 L₀) :=
        ∑ j ∈ P_OK.support, Polynomial.monomial j (coeffOL0 j)
      have hP_map : P_OL0.map (algebraMap (𝓞 L₀) (𝓞 K)) = P_OK := by
        ext j
        rw [Polynomial.coeff_map]
        simp only [P_OL0, Polynomial.finsetSum_coeff]
        by_cases hj : j ∈ P_OK.support
        · rw [Finset.sum_eq_single j]
          · simp only [Polynomial.coeff_monomial, ↓reduceIte]
            rfl
          · intro b _ hb
            rw [Polynomial.coeff_monomial, ite_eq_right hb]
          · intro hnot; exact absurd hj hnot
        · rw [Finset.sum_eq_zero]
          · simp only [Polynomial.mem_support_iff, not_not] at hj
            rw [hj, map_zero]
          · intro b hb
            have hne : b ≠ j := fun h => hj (h ▸ hb)
            rw [Polynomial.coeff_monomial, ite_eq_right hne]
      -- Reduce modulo `v.asIdeal`
      let mkV : 𝓞 K →+* (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.mk v.asIdeal
      let mkV0 : 𝓞 L₀ →+* (𝓞 L₀ ⧸ v₀.asIdeal) := Ideal.Quotient.mk v₀.asIdeal
      let xbar : 𝓞 K ⧸ v.asIdeal := mkV x
      let n : ℕ := Fintype.card Gal(K/L₀)
      have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
      have hred_OK : P_OK.map mkV = (Polynomial.X - Polynomial.C xbar) ^ n := by
        simp only [P_OK, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hterm : ∀ σ : Gal(K/L₀), mkV (σ • x) = xbar := fun σ => by
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_lt_one_iff]
          exact htoGalQ_abv σ x
        simp [hterm, n]
      have hred_comm : (P_OL0.map mkV0).map ι = (Polynomial.X - Polynomial.C xbar) ^ n := by
        rw [Polynomial.map_map]
        have hcomp : ι.comp mkV0 = mkV.comp (algebraMap (𝓞 L₀) (𝓞 K)) := by
          ext a; rfl
        rw [hcomp, ← Polynomial.map_map, hP_map, hred_OK]
      -- Factor out the `p`-part of `n = p^a * m` with `p ∤ m`
      let a : ℕ := n.factorization p
      let m : ℕ := n / p ^ a
      have hfac : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn_pos.ne'
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => hndvd (hm0 ▸ dvd_zero p)
      have hpow_eq : (Polynomial.X - Polynomial.C xbar) ^ n =
          (Polynomial.X ^ p ^ a - Polynomial.C (xbar ^ p ^ a)) ^ m := by
        rw [← hfac, pow_mul]
        congr 1
        rw [sub_pow_char_pow (R := (𝓞 K ⧸ v.asIdeal)[X]) (p := p), map_pow]
      -- Read off the coefficient of `X ^ (p^a * (m - 1))`
      let idx : ℕ := p ^ a * (m - 1)
      have hcoeff_rhs : ((Polynomial.X ^ p ^ a - Polynomial.C (xbar ^ p ^ a)) ^ m).coeff idx =
          -(m : 𝓞 K ⧸ v.asIdeal) * xbar ^ p ^ a := by
        rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (m - 1)]
        · have hsub : m - (m - 1) = 1 := by omega
          have hch : m.choose (m - 1) = m := by
            rw [← Nat.choose_symm (by omega : m - 1 ≤ m), hsub, Nat.choose_one_right]
          rw [hsub, pow_one, ← pow_mul, hch, ← map_neg, Polynomial.coeff_mul_natCast,
            Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left rfl]
          ring
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hj_ne : idx ≠ p ^ a * j := fun h => hne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h.symm)
          rw [← pow_mul, ← map_neg, ← map_pow, Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_C,
            Polynomial.coeff_X_pow, ite_eq_right hj_ne, zero_mul, zero_mul]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hm_ne0 : (m : 𝓞 L₀ ⧸ v₀.asIdeal) ≠ 0 := by
        intro h0
        exact hndvd ((CharP.cast_eq_zero_iff (𝓞 L₀ ⧸ v₀.asIdeal) p m).mp h0)
      have hcoeff_eq : ι ((P_OL0.map mkV0).coeff idx) = -(m : 𝓞 K ⧸ v.asIdeal) * xbar ^ p ^ a := by
        rw [← Polynomial.coeff_map, hred_comm, hpow_eq, hcoeff_rhs]
      let c₀ : 𝓞 L₀ ⧸ v₀.asIdeal := -(m : 𝓞 L₀ ⧸ v₀.asIdeal)⁻¹ * (P_OL0.map mkV0).coeff idx
      have hc₀ : ι c₀ = xbar ^ p ^ a := by
        have hι_m : ι (m : 𝓞 L₀ ⧸ v₀.asIdeal) = (m : 𝓞 K ⧸ v.asIdeal) := map_natCast ι m
        have hι_m_ne : (m : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by
          rw [← hι_m]; exact (map_ne_zero_iff ι ι.injective).mpr hm_ne0
        have h1 : ι c₀ = -(m : 𝓞 K ⧸ v.asIdeal)⁻¹ * (-(m : 𝓞 K ⧸ v.asIdeal) * xbar ^ p ^ a) := by
          simp only [c₀, map_mul, map_neg, map_inv₀, hι_m, hcoeff_eq]
        rw [h1]
        field_simp [hι_m_ne]
      -- Frobenius `y ↦ y ^ (p ^ a)` on the finite field `𝓞 L₀ ⧸ v₀.asIdeal` is injective, hence surjective
      have hfrob_inj : Function.Injective (fun y : 𝓞 L₀ ⧸ v₀.asIdeal => y ^ p ^ a) := by
        intro y₁ y₂ h
        dsimp only at h
        have hsub : (y₁ - y₂) ^ p ^ a = 0 := by
          rw [sub_pow_char_pow (R := 𝓞 L₀ ⧸ v₀.asIdeal) (p := p), h, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      obtain ⟨y, hy⟩ := Finite.surjective_of_injective hfrob_inj c₀
      dsimp only at hy
      refine ⟨y, ?_⟩
      have hpow_y : (ι y - xbar) ^ p ^ a = 0 := by
        rw [sub_pow_char_pow (R := 𝓞 K ⧸ v.asIdeal) (p := p), ← map_pow, hy, hc₀, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow_y)
    -- `ι` is bijective, so `absNorm v = absNorm v₀`, hence `v.relF = 1`
    have hrelF1 : v.relF (algebraMap L₀ K) = 1 := by
      have hcard_eq : Nat.card (𝓞 L₀ ⧸ v₀.asIdeal) = Nat.card (𝓞 K ⧸ v.asIdeal) :=
        Nat.card_congr (Equiv.ofBijective ι ⟨ι.injective, hι_surj⟩)
      have habs_eq : v₀.asIdeal.absNorm = v.asIdeal.absNorm := by
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
        exact hcard_eq
      have hpow := FinPlace.absNorm_relF (i := algebraMap L₀ K) (w := v) rfl
      rw [← habs_eq] at hpow
      have hgt1 : 1 < v₀.asIdeal.absNorm := by
        rw [v₀.absNorm_eq]
        exact one_lt_pow₀ v₀.resPrime.property.one_lt v₀.f_pos.ne'
      have hpow1 : v₀.asIdeal.absNorm ^ 1 = v₀.asIdeal.absNorm ^ v.relF (algebraMap L₀ K) := by
        simpa using hpow
      exact (Nat.pow_right_injective hgt1 hpow1).symm
    have hsurj : ∀ x : 𝓞 K, ∃ a : 𝓞 L₀, x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal := by
      intro x
      obtain ⟨z, hz⟩ := hι_surj (Ideal.Quotient.mk v.asIdeal x)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨a, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hz.symm
    exact ⟨hrelF1, hsurj⟩
  have hrelF : v.relF (algebraMap L₀ K) = 1 := hrelF_and_surj.1
  have hsurj_res : ∀ x : 𝓞 K, ∃ a : 𝓞 L₀,
      x - RingOfIntegers.mapRingHom (algebraMap L₀ K) a ∈ v.asIdeal := hrelF_and_surj.2
  -- Step 3: `v.relE (algebraMap L₀ K) = |I|` via `Place.sum_relDeg`
  have hrelE_eq_card : v.relE (algebraMap L₀ K) = Nat.card I := by
    have hsum := Place.sum_relDeg L₀ K v₀.place
    have hsub : ∀ w : Place.Above (algebraMap L₀ K) v₀.place, w.val = v.place := by
      rintro ⟨w, hw⟩
      cases w with
      | inf w' =>
        have hinf : Place.IsInf (v₀.place) := hw ▸ (Place.isInf_comap (algebraMap L₀ K) (Place.inf w')).mpr (by simp [Place.IsInf])
        exact absurd hinf (by simp [FinPlace.place, Place.IsInf])
      | fin w' =>
        have hcom : w'.comap (algebraMap L₀ K) = v₀ := Place.fin.inj hw
        exact congrArg Place.fin (huniq w' hcom)
    have hsum_single : ∑ w : Place.Above (algebraMap L₀ K) v₀.place,
        Place.relDeg (algebraMap L₀ K) w.val = Place.relDeg (algebraMap L₀ K) v.place := by
      rw [Finset.sum_eq_single (⟨v.place, rfl⟩ : Place.Above (algebraMap L₀ K) v₀.place)]
      · intro w _ hne
        exact absurd (Subtype.ext (hsub w)) hne
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum_single, FinPlace.relDeg_fin, hrelF, mul_one,
      IntermediateField.finrank_fixedField_eq_card I] at hsum
    exact hsum
  -- Step 4: `v.e ≤ |I|` via `decompSubgroup v →* Gal(k_v / ZMod p)` with kernel `I`
  have hv_e_le : v.e ≤ Nat.card I := by
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : CharP (𝓞 K ⧸ v.asIdeal) p := charP_residueField v
    have : Finite (𝓞 K ⧸ v.asIdeal) := finite_residueField v
    let : Algebra (ZMod p) (𝓞 K ⧸ v.asIdeal) := ZMod.algebra _ p
    let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    have hfin_kv : Module.finrank (ZMod p) (𝓞 K ⧸ v.asIdeal) = v.f := by
      have hcard1 : Fintype.card (𝓞 K ⧸ v.asIdeal) = p ^ v.f := by
        rw [← Nat.card_eq_fintype_card, natCard_residueField]
      have hcard2 := Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓞 K ⧸ v.asIdeal)
      rw [ZMod.card p, hcard1] at hcard2
      exact (Nat.pow_right_injective hp.two_le hcard2).symm
    have hcard_aut_le : Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) ≤ v.f := by
      let kTop := IntermediateField.fixedField
        (⊤ : Subgroup ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)))
      have h1 : Module.finrank kTop (𝓞 K ⧸ v.asIdeal) =
          Nat.card (⊤ : Subgroup ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))) :=
        IntermediateField.finrank_fixedField_eq_card ⊤
      have h2 : Nat.card (⊤ : Subgroup ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))) =
          Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      have h3 := Module.finrank_mul_finrank (ZMod p) kTop (𝓞 K ⧸ v.asIdeal)
      rw [h1, h2, hfin_kv] at h3
      have hpos : 0 < Module.finrank (ZMod p) kTop := Module.finrank_pos
      calc Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))
          ≤ Module.finrank (ZMod p) kTop *
              Nat.card ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) :=
            Nat.le_mul_of_pos_left _ hpos
        _ = v.f := h3
    -- Construct the homomorphism `ψ : decompSubgroup v →* ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal))`
    let mkAut : decompSubgroup v → ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) := fun σ =>
      let f : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
        Ideal.quotientMap v.asIdeal (RingOfIntegers.mapRingHom σ.1.toRingHom)
          (fun x hx => (mem_asIdeal_smul_iff_of_mem_decompSubgroup σ.2 x).mpr hx)
      let g : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 K ⧸ v.asIdeal) :=
        Ideal.quotientMap v.asIdeal (RingOfIntegers.mapRingHom σ.1.symm.toRingHom)
          (fun x hx => (mem_asIdeal_smul_iff_of_mem_decompSubgroup (Subgroup.inv_mem _ σ.2) x).mpr hx)
      { toFun := f
        invFun := g
        left_inv := fun z => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk v.asIdeal (RingOfIntegers.mapRingHom σ.1.symm.toRingHom
            (RingOfIntegers.mapRingHom σ.1.toRingHom x)) = Ideal.Quotient.mk v.asIdeal x
          congr 1; apply Subtype.ext; exact σ.1.symm_apply_apply (x : K)
        right_inv := fun z => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk v.asIdeal (RingOfIntegers.mapRingHom σ.1.toRingHom
            (RingOfIntegers.mapRingHom σ.1.symm.toRingHom x)) = Ideal.Quotient.mk v.asIdeal x
          congr 1; apply Subtype.ext; exact σ.1.apply_symm_apply (x : K)
        map_mul' := map_mul f
        map_add' := map_add f
        commutes' := fun r => by
          obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
          simp only [map_intCast] }
    let ψ : decompSubgroup v →* ((𝓞 K ⧸ v.asIdeal) ≃ₐ[ZMod p] (𝓞 K ⧸ v.asIdeal)) := {
      toFun := mkAut
      map_one' := by
        ext z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        rfl
      map_mul' := fun σ τ => by
        ext z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        rfl
    }
    have hker_card : Nat.card ψ.ker = Nat.card I := by
      refine Nat.card_congr {
        toFun := fun x => ⟨x.1.1, fun y => by
          have h1 : ψ x.1 (Ideal.Quotient.mk v.asIdeal y) = Ideal.Quotient.mk v.asIdeal y := by
            have := x.2
            rw [MonoidHom.mem_ker] at this
            rw [this, AlgEquiv.one_apply]
          change Ideal.Quotient.mk v.asIdeal (x.1.1 • y) = Ideal.Quotient.mk v.asIdeal y at h1
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_lt_one_iff] at h1
          exact h1⟩
        invFun := fun y => ⟨⟨y.1, inertiaSubgroup_le_decompSubgroup v y.2⟩, by
          rw [MonoidHom.mem_ker]
          ext z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk v.asIdeal (y.1 • x) = Ideal.Quotient.mk v.asIdeal x
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← v.abv_lt_one_iff]
          exact y.2 x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    have hdecomp_eq : Nat.card (decompSubgroup v) = Nat.card ψ.ker * Nat.card ψ.range := by
      have hlag := Subgroup.card_mul_index ψ.ker
      have hidx : ψ.ker.index = Nat.card ψ.range := by
        rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
      rw [← hidx]
      exact hlag.symm
    have hrange_le : Nat.card ψ.range ≤ v.f :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hcard_aut_le
    have hmul_le : v.e * v.f ≤ Nat.card I * v.f := by
      calc v.e * v.f = Nat.card (decompSubgroup v) := (natCard_decompSubgroup v).symm
        _ = Nat.card I * Nat.card ψ.range := by rw [hdecomp_eq, hker_card]
        _ ≤ Nat.card I * v.f := Nat.mul_le_mul_left _ hrange_le
    exact Nat.le_of_mul_le_mul_right hmul_le v.f_pos
  -- Step 5: Combine `v.e = v₀.e * |I|` with `v.e ≤ |I|`
  have he_tower : v.e = v₀.e * Nat.card I := by
    rw [← hrelE_eq_card]
    exact FinPlace.e_eq (i := algebraMap L₀ K) rfl
  have hv0_e : v₀.e = 1 := by
    have hposI : 0 < Nat.card I := Nat.card_pos_iff.mpr ⟨⟨1, Subgroup.one_mem _⟩, inferInstance⟩
    have hle1 : v₀.e ≤ 1 := by
      have : v₀.e * Nat.card I ≤ 1 * Nat.card I := by simpa [he_tower] using hv_e_le
      exact Nat.le_of_mul_le_mul_right this hposI
    have hge1 : 1 ≤ v₀.e := v₀.e_pos
    omega
  have hcard_eq : Nat.card I = v.e := by
    rw [he_tower, hv0_e, one_mul]
  exact ⟨hcard_eq, hrelF, hrelE_eq_card.trans hcard_eq, hv0_e, huniq, hsurj_res⟩

lemma inertiaSubgroup_eq_bot_of_not_dvd_discr [IsGalois ℚ K] {v : FinPlace K}
    (hndvd : ¬ (v.resPrime.val : ℤ) ∣ NumberField.discr K) :
    inertiaSubgroup v = ⊥ := by
  have hcard := (inertia_ramification_facts v).1
  have hnot_dvd_diff : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 K) := by
    intro hdvd
    have hnorm_dvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 K)) :=
      map_dvd Ideal.absNorm hdvd
    rw [v.absNorm_eq, NumberField.absNorm_differentIdeal K (𝓞 K)] at hnorm_dvd
    have hp_dvd : v.resPrime.val ∣ (NumberField.discr K).natAbs :=
      (dvd_pow_self _ v.f_pos.ne').trans hnorm_dvd
    exact hndvd (Int.natCast_dvd.mpr hp_dvd)
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := not_dvd_differentIdeal_iff.mp hnot_dvd_diff
  have he1 : v.e = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  rw [he1] at hcard
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have : Subsingleton (inertiaSubgroup v) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨σ, hσ⟩ : inertiaSubgroup v) 1)

/-- Choice of an integral uniformizer `ϖ ∈ v.asIdeal \ v.asIdeal ^ 2`. -/
def uniformizer (v : FinPlace K) : 𝓞 K :=
  Classical.choose <| SetLike.exists_of_lt <|
    Ideal.pow_lt_self v.asIdeal v.ne_bot v.isMaximal.ne_top 2 le_rfl

lemma uniformizer_mem (v : FinPlace K) : uniformizer v ∈ v.asIdeal :=
  (Classical.choose_spec <| SetLike.exists_of_lt <|
    Ideal.pow_lt_self v.asIdeal v.ne_bot v.isMaximal.ne_top 2 le_rfl).1

lemma uniformizer_not_mem_sq (v : FinPlace K) : uniformizer v ∉ v.asIdeal ^ 2 :=
  (Classical.choose_spec <| SetLike.exists_of_lt <|
    Ideal.pow_lt_self v.asIdeal v.ne_bot v.isMaximal.ne_top 2 le_rfl).2

lemma uniformizer_ne_zero (v : FinPlace K) : uniformizer v ≠ 0 := fun h =>
  uniformizer_not_mem_sq v (h ▸ Ideal.zero_mem _)

lemma abv_uniformizer (v : FinPlace K) :
    v.abv (uniformizer v : K) = v.step ^ (-1 : ℤ) := by
  have hne : (uniformizer v : K) ≠ 0 := by exact_mod_cast uniformizer_ne_zero v
  rw [v.abv_eq_step hne]
  set n : ℤ := WithZero.log (v.valuation K (uniformizer v : K))
  have hle1 : v.step ^ n ≤ v.step ^ (-1 : ℤ) := by
    rw [← v.abv_eq_step hne]
    simpa using (v.mem_pow_iff (uniformizer v) 1).mp (by simpa using uniformizer_mem v)
  have hgt2 : ¬ v.step ^ n ≤ v.step ^ (-2 : ℤ) := by
    rw [← v.abv_eq_step hne]
    simpa using mt (v.mem_pow_iff (uniformizer v) 2).mpr (uniformizer_not_mem_sq v)
  have hn_le : n ≤ -1 := (zpow_le_zpow_iff_right₀ v.one_lt_step).mp hle1
  have hn_gt : -2 < n := lt_of_not_ge (mt (zpow_le_zpow_iff_right₀ v.one_lt_step).mpr hgt2)
  have hn : n = -1 := by omega
  rw [hn]

lemma multiplicity_span_uniformizer (v : FinPlace K) :
    multiplicity v.asIdeal (Ideal.span {uniformizer v}) = 1 := by
  have hval := v.intValuation_eq_exp_neg_multiplicity (uniformizer_ne_zero v)
  have habv := abv_uniformizer v
  rw [v.abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval] at habv
  have hinj := WithZero.exp_injective habv
  omega

/-- True Fontaine/Neukirch equal-frequency ramification contact weight at place `v`
(`spectral-main.tex` L14837): `c_v(σ) = -log |ϖ - σ ϖ|_v` for `σ ∈ I_v \ {1}`, else `0`. -/
def placeContactWeight (v : FinPlace K) (σ : Gal(K/ℚ)) : ℝ :=
  if σ ∈ inertiaSubgroup v ∧ σ ≠ 1 then
    -Real.log (v.abv ((uniformizer v : K) - σ (uniformizer v : K)))
  else 0

lemma placeContactWeight_nonneg (v : FinPlace K) (σ : Gal(K/ℚ)) :
    0 ≤ placeContactWeight v σ := by
  unfold placeContactWeight
  split_ifs with h
  · have hle : v.abv ((uniformizer v : K) - σ (uniformizer v : K)) ≤ 1 := by
      have h1 := v.abv_le_one (uniformizer v)
      have h2 := v.abv_le_one (σ • uniformizer v)
      rw [sub_eq_add_neg]
      have hsub := v.isNonarchimedean (uniformizer v : K) (-(σ (uniformizer v : K)))
      rw [map_neg_eq_map] at hsub
      exact hsub.trans (max_le h1 h2)
    have hpos : 0 ≤ v.abv ((uniformizer v : K) - σ (uniformizer v : K)) := v.abv.nonneg _
    by_cases h0 : v.abv ((uniformizer v : K) - σ (uniformizer v : K)) = 0
    · rw [h0, Real.log_zero, neg_zero]
    · exact neg_nonneg.mpr (Real.log_nonpos hpos hle)
  · exact le_rfl

lemma placeContactWeight_symm (v : FinPlace K) (σ : Gal(K/ℚ)) :
    placeContactWeight v σ⁻¹ = placeContactWeight v σ := by
  unfold placeContactWeight
  have hiff : (σ⁻¹ ∈ inertiaSubgroup v ∧ σ⁻¹ ≠ 1) ↔ (σ ∈ inertiaSubgroup v ∧ σ ≠ 1) := by
    simp
  by_cases h : σ ∈ inertiaSubgroup v ∧ σ ≠ 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    congr 2
    calc v.abv ((uniformizer v : K) - σ⁻¹ (uniformizer v : K))
        = v.abv (σ ((uniformizer v : K) - σ⁻¹ (uniformizer v : K))) :=
          (abv_apply_of_mem_inertiaSubgroup h.1 _).symm
      _ = v.abv (σ (uniformizer v : K) - (uniformizer v : K)) := by
          rw [map_sub]
          have hc : σ (σ⁻¹ (uniformizer v : K)) = (uniformizer v : K) := σ.apply_symm_apply _
          rw [hc]
      _ = v.abv ((uniformizer v : K) - σ (uniformizer v : K)) := by
          rw [← neg_sub, map_neg_eq_map]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma placeContactWeight_outside (v : FinPlace K) (σ : Gal(K/ℚ))
    (hσ : σ ∉ inertiaSubgroup v ∨ σ = 1) : placeContactWeight v σ = 0 := by
  unfold placeContactWeight
  refine ite_eq_right ?_
  rintro ⟨hm, hne⟩
  rcases hσ with hnot | rfl
  · exact hnot hm
  · exact hne rfl

/-- Exact local different identity (Neukirch Prop. III.2.4):
`∑_{σ : Gal(K/ℚ)} placeContactWeight v σ = m_v(𝒟_{K/ℚ}) * log (v.step)`. -/
theorem sum_placeContactWeight_eq_multiplicity_mul_log_step [IsGalois ℚ K] (v : FinPlace K) :
    ∑ σ : Gal(K/ℚ), placeContactWeight v σ =
      (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) : ℝ) * Real.log v.step := by
  set I := inertiaSubgroup v
  let L₀ := IntermediateField.fixedField I
  have : NumberField L₀ := {}
  let v₀ := v.comap (algebraMap L₀ K)
  obtain ⟨hcard_I, hrelF, hrelE, hv0_e, huniq, hsurj_res⟩ := inertia_ramification_facts v
  let : Algebra (𝓞 L₀) (𝓞 K) := (RingOfIntegers.mapRingHom (algebraMap L₀ K)).toAlgebra
  have : IsScalarTower ℤ (𝓞 L₀) (𝓞 K) := IsScalarTower.of_algebraMap_eq fun n => by
    apply Subtype.ext; simp
  have : IsScalarTower (𝓞 L₀) L₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L₀) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (𝓞 L₀) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.IsIntegral (𝓞 L₀) (𝓞 K) := Algebra.IsIntegral.of_finite (𝓞 L₀) (𝓞 K)
  have : IsIntegralClosure (𝓞 K) (𝓞 L₀) K := {
    algebraMap_injective := RingOfIntegers.coe_injective
    isIntegral_iff := fun {x} =>
      ⟨fun hx => ⟨⟨x, isIntegral_trans (R := ℤ) (A := 𝓞 L₀) x hx⟩, rfl⟩,
       fun ⟨y, hy⟩ => hy ▸ y.2.tower_top⟩
  }
  have : v.asIdeal.LiesOver v₀.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : v₀.asIdeal.IsMaximal := v₀.isMaximal
  -- Step 1: `¬ v₀.asIdeal ∣ differentIdeal ℤ (𝓞 L₀)` because `v₀.e = 1`
  have hv0_ndvd : ¬ v₀.asIdeal ∣ differentIdeal ℤ (𝓞 L₀) := by
    set Ip : Ideal (𝓞 L₀) := Ideal.map (algebraMap ℤ (𝓞 L₀)) (v₀.asIdeal.under ℤ)
    have hIp_ne : Ip ≠ ⊥ := by
      apply Ideal.map_ne_bot_of_ne_bot
      rw [v₀.under_int]
      simpa using v₀.resPrime.property.ne_zero
    have hcount1 : Multiset.count v₀.asIdeal (UniqueFactorizationMonoid.normalizedFactors Ip) = 1 := by
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (v₀.asIdeal.under ℤ)
        v₀.asIdeal hIp_ne]
      exact hv0_e
    have hv0_mem_fac : v₀.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors Ip := by
      rw [← Multiset.count_pos, hcount1]; exact Nat.one_pos
    let Q : Ideal (𝓞 L₀) := ((UniqueFactorizationMonoid.normalizedFactors Ip).erase v₀.asIdeal).prod
    have hmul : v₀.asIdeal * Q = Ip := by
      rw [← Multiset.prod_cons, Multiset.cons_erase hv0_mem_fac,
        Ideal.prod_normalizedFactors_eq_self hIp_ne]
    have hnot_dvd_Q : ¬ v₀.asIdeal ∣ Q := by
      intro hdvd
      have hQ_ne : Q ≠ ⊥ := fun h0 => hIp_ne (by rw [← hmul, h0, Ideal.mul_bot])
      have hnorm : normalize v₀.asIdeal = v₀.asIdeal := normalize_eq _
      have hprime : Prime v₀.asIdeal := Ideal.prime_of_isPrime v₀.ne_bot v₀.isPrime
      have hirr : Irreducible v₀.asIdeal := hprime.irreducible
      have hfm : FiniteMultiplicity v₀.asIdeal Q := FiniteMultiplicity.of_prime_left hprime hQ_ne
      have hpos : 0 < Multiset.count v₀.asIdeal (UniqueFactorizationMonoid.normalizedFactors Q) := by
        rw [← hnorm, ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hQ_ne]
        exact multiplicity_pos_of_dvd hdvd hfm
      have hfac_Ip : UniqueFactorizationMonoid.normalizedFactors Ip =
          v₀.asIdeal ::ₘ UniqueFactorizationMonoid.normalizedFactors Q := by
        rw [← hmul, UniqueFactorizationMonoid.normalizedFactors_mul v₀.ne_bot hQ_ne,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, hnorm,
          Multiset.singleton_add]
      rw [hfac_Ip, Multiset.count_cons_self] at hcount1
      omega
    have hcop : IsCoprime v₀.asIdeal Q := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_cases htop : v₀.asIdeal ⊔ Q = ⊤
      · exact htop
      · exfalso
        have heq : v₀.asIdeal = v₀.asIdeal ⊔ Q := v₀.isMaximal.eq_of_le htop le_sup_left
        exact hnot_dvd_Q (Ideal.dvd_iff_le.mpr (le_sup_right.trans heq.symm.le))
    have : (v₀.asIdeal.under ℤ).IsMaximal := by
      rw [v₀.under_int]
      exact PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa using v₀.resPrime.property)).irreducible
    have : Finite (ℤ ⧸ v₀.asIdeal.under ℤ) := by
      rw [v₀.under_int]
      have hcard : Nat.card (ℤ ⧸ Ideal.span {(v₀.resPrime.val : ℤ)}) = v₀.resPrime.val := by
        rw [Nat.card_congr (Int.quotientSpanNatEquivZMod v₀.resPrime.val).toEquiv, Nat.card_zmod]
      exact Nat.finite_of_card_ne_zero (hcard.symm ▸ v₀.resPrime.property.ne_zero)
    exact not_dvd_differentIdeal_of_isCoprime ℤ v₀.asIdeal Q hcop hmul
  -- Hence `multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) = multiplicity v.asIdeal (differentIdeal (𝓞 L₀) (𝓞 K))`
  have hmult_tower : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) =
      multiplicity v.asIdeal (differentIdeal (𝓞 L₀) (𝓞 K)) := by
    have hdiff_eq := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 L₀) (𝓞 K)
    set D_rel := differentIdeal (𝓞 L₀) (𝓞 K)
    set D_bot := Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) (differentIdeal ℤ (𝓞 L₀))
    have hD_rel_ne : D_rel ≠ ⊥ := differentIdeal_ne_bot
    have hD_bot_ne : D_bot ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
    have hndvd_bot : ¬ v.asIdeal ∣ D_bot := by
      intro hdvd
      apply hv0_ndvd
      rw [Ideal.dvd_iff_le] at hdvd ⊢
      intro x hx
      have hx' : algebraMap (𝓞 L₀) (𝓞 K) x ∈ v.asIdeal := hdvd (Ideal.mem_map_of_mem _ hx)
      exact hx'
    have hirr : Irreducible v.asIdeal :=
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    have hnorm : normalize v.asIdeal = v.asIdeal := normalize_eq _
    rw [hdiff_eq,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr (mul_ne_zero hD_rel_ne hD_bot_ne),
      UniqueFactorizationMonoid.normalizedFactors_mul hD_rel_ne hD_bot_ne,
      Multiset.count_add,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hD_rel_ne,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hD_bot_ne,
      multiplicity_eq_zero_of_not_dvd hndvd_bot, add_zero]
  -- Step 2: `(↥L₀)[(uniformizer v : K)] = ⊤`
  set ϖ := uniformizer v
  have hϖ_top : IntermediateField.adjoin L₀ {(ϖ : K)} = ⊤ := by
    set F := IntermediateField.adjoin L₀ {(ϖ : K)}
    have : NumberField F := {}
    let vF := v.comap (algebraMap F K)
    have hvF_relE : v.relE (algebraMap F K) = 1 := by
      have hϖ_mem : (ϖ : K) ∈ F := IntermediateField.mem_adjoin_simple_self L₀ (ϖ : K)
      let ϖF : F := ⟨(ϖ : K), hϖ_mem⟩
      have hϖF_ne : ϖF ≠ 0 := fun h =>
        uniformizer_ne_zero v (Subtype.ext (show (ϖ : K) = 0 from congrArg Subtype.val h))
      have habv_eq : vF.abv ϖF = v.abv (ϖ : K) := FinPlace.abv_comap (algebraMap F K) v ϖF
      rw [abv_uniformizer v, vF.abv_eq_step hϖF_ne] at habv_eq
      set m : ℤ := WithZero.log (vF.valuation F ϖF)
      have hstep : vF.step = v.step ^ v.relE (algebraMap F K) :=
        (FinPlace.step_pow_relE (i := algebraMap F K) rfl).symm
      rw [hstep, ← zpow_natCast, ← zpow_mul] at habv_eq
      have heq_exp : (v.relE (algebraMap F K) : ℤ) * m = -1 :=
        (zpow_right_injective₀ v.step_pos v.one_lt_step.ne') habv_eq
      have hdvd1 : (v.relE (algebraMap F K) : ℤ) ∣ (-1 : ℤ) := ⟨m, heq_exp.symm⟩
      have hdvd1_nat : v.relE (algebraMap F K) ∣ 1 := by
        simpa using Int.natCast_dvd.mp (dvd_neg.mp hdvd1)
      exact Nat.eq_one_of_dvd_one hdvd1_nat
    have hvF_relF : v.relF (algebraMap F K) = 1 := by
      have hcomp := FinPlace.relF_comp (algebraMap L₀ F) (algebraMap F K) v
      have hcomp_eq : (algebraMap F K).comp (algebraMap L₀ F) = algebraMap L₀ K := rfl
      rw [hcomp_eq, hrelF] at hcomp
      exact Nat.eq_one_of_mul_eq_one_left hcomp.symm
    have huniqF : ∀ w : FinPlace K, w.comap (algebraMap F K) = vF → w = v := fun w hw => by
      apply huniq w
      have hcomp_eq : (algebraMap F K).comp (algebraMap L₀ F) = algebraMap L₀ K := rfl
      rw [← hcomp_eq, FinPlace.comap_comp, hw]
      exact (FinPlace.comap_comp (algebraMap L₀ F) (algebraMap F K) v).symm
    have hfin1 : Module.finrank F K = 1 := by
      have hsum := Place.sum_relDeg F K vF.place
      have hsub : ∀ w : Place.Above (algebraMap F K) vF.place, w.val = v.place := by
        rintro ⟨w, hw⟩
        cases w with
        | inf w' =>
          have hinf : Place.IsInf (vF.place) := hw ▸ (Place.isInf_comap (algebraMap F K) (Place.inf w')).mpr (by simp [Place.IsInf])
          exact absurd hinf (by simp [FinPlace.place, Place.IsInf])
        | fin w' =>
          exact congrArg Place.fin (huniqF w' (Place.fin.inj hw))
      have hsum_single : ∑ w : Place.Above (algebraMap F K) vF.place,
          Place.relDeg (algebraMap F K) w.val = Place.relDeg (algebraMap F K) v.place := by
        rw [Finset.sum_eq_single (⟨v.place, rfl⟩ : Place.Above (algebraMap F K) vF.place)]
        · intro w _ hne
          exact absurd (Subtype.ext (hsub w)) hne
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hsum_single, FinPlace.relDeg_fin, hvF_relE, hvF_relF, mul_one] at hsum
      exact hsum.symm
    -- `finrank F K = 1` implies `F = ⊤`
    rw [eq_top_iff]
    intro x _
    have hle : Module.finrank L₀ F = Module.finrank L₀ K := by
      have hm := Module.finrank_mul_finrank L₀ F K
      rw [hfin1, mul_one] at hm
      exact hm
    have htop_sub : F.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq hle
    exact (SetLike.ext_iff.mp htop_sub x).mpr trivial
  -- Step 3: `¬ v.asIdeal ∣ conductor (𝓞 L₀) ϖ` via Nakayama
  have hndvd_cond : ¬ v.asIdeal ∣ conductor (𝓞 L₀) ϖ := by
    let N : Submodule (𝓞 L₀) (𝓞 K) := (Algebra.adjoin (𝓞 L₀) {ϖ}).toSubmodule
    have hcount_le_of_dvd : ∀ {A B : Ideal (𝓞 K)}, B ≠ ⊥ → A ∣ B → ∀ P,
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors A) ≤
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors B) := by
      rintro A B hB ⟨C, rfl⟩ P
      have hA : A ≠ ⊥ := left_ne_zero_of_mul hB
      have hC : C ≠ ⊥ := right_ne_zero_of_mul hB
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hA hC, Multiset.count_add]
      exact Nat.le_add_right _ _
    -- `Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1) = v.asIdeal ^ j`
    have hspan_sup : ∀ j : ℕ, Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1) = v.asIdeal ^ j := by
      intro j
      set J := Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1)
      have hle : J ≤ v.asIdeal ^ j := by
        refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ j))
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.pow_mem_pow (uniformizer_mem v) j
      have hJ_ne : J ≠ ⊥ := fun h0 =>
        pow_ne_zero (j + 1) v.ne_bot (le_bot_iff.mp (le_sup_right.trans h0.le))
      have hvj_ne : v.asIdeal ^ j ≠ ⊥ := pow_ne_zero j v.ne_bot
      have hv_irr : Irreducible v.asIdeal :=
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
      -- Compare `normalizedFactors` counts at every ideal `P`
      suffices hfac : UniqueFactorizationMonoid.normalizedFactors J =
          UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j) by
        rw [← Ideal.prod_normalizedFactors_eq_self hJ_ne,
          ← Ideal.prod_normalizedFactors_eq_self hvj_ne, hfac]
      ext P
      have hcount_ge : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j)) ≤
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) :=
        hcount_le_of_dvd hJ_ne (Ideal.dvd_iff_le.mpr hle) P
      have hcount_le : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) ≤
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j)) := by
        by_cases hPv : P = v.asIdeal
        · subst hPv
          have hspan_ne : Ideal.span {ϖ ^ j} ≠ ⊥ := by
            rw [ne_eq, Ideal.span_singleton_eq_bot]
            exact pow_ne_zero j (uniformizer_ne_zero v)
          have hle_span := hcount_le_of_dvd (A := J) hspan_ne (Ideal.dvd_iff_le.mpr le_sup_left) v.asIdeal
          have hspan_eq : Ideal.span {ϖ ^ j} = Ideal.span {ϖ} ^ j := by
            rw [Ideal.span_singleton_pow]
          have hvarpi_ne : Ideal.span {ϖ} ≠ ⊥ := by
            rw [ne_eq, Ideal.span_singleton_eq_bot]
            exact uniformizer_ne_zero v
          have hc_span : Multiset.count v.asIdeal
              (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {ϖ ^ j})) = j := by
            rw [hspan_eq, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              ← normalize_eq v.asIdeal,
              ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hv_irr hvarpi_ne,
              multiplicity_span_uniformizer v, mul_one]
          have hc_vj : Multiset.count v.asIdeal
              (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ j)) = j := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hv_irr, normalize_eq,
              Multiset.count_singleton_self, mul_one]
          omega
        · have hle_pow := hcount_le_of_dvd (A := J) (pow_ne_zero (j + 1) v.ne_bot)
            (Ideal.dvd_iff_le.mpr le_sup_right) P
          have hc_pow : Multiset.count P
              (UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ (j + 1))) = 0 := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hv_irr, normalize_eq,
              Multiset.count_singleton, ite_eq_right hPv, mul_zero]
          omega
      exact le_antisymm hcount_le hcount_ge
    -- Inductively: `∀ j, N ⊔ (v.asIdeal ^ j).restrictScalars (𝓞 L₀) = ⊤`
    have hN_sup : ∀ j : ℕ, N ⊔ (v.asIdeal ^ j).restrictScalars (𝓞 L₀) = ⊤ := by
      intro j
      induction j with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        exact sup_top_eq _
      | succ j ih =>
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ N ⊔ (v.asIdeal ^ j).restrictScalars (𝓞 L₀) := ih ▸ trivial
        obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
        have hy' : y ∈ Ideal.span {ϖ ^ j} ⊔ v.asIdeal ^ (j + 1) := by
          rw [hspan_sup j]; exact hy
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy'
        rw [Ideal.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        obtain ⟨a, ha⟩ := hsurj_res c
        have hrew : n + (ϖ ^ j * c + z) =
            (n + algebraMap (𝓞 L₀) (𝓞 K) a * ϖ ^ j) + ((c - algebraMap (𝓞 L₀) (𝓞 K) a) * ϖ ^ j + z) := by
          ring
        rw [hrew]
        refine Submodule.add_mem_sup ?_ ?_
        · refine N.add_mem hn ?_
          change algebraMap (𝓞 L₀) (𝓞 K) a * ϖ ^ j ∈ Algebra.adjoin (𝓞 L₀) {ϖ}
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
            (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ϖ)) j)
        · change (c - algebraMap (𝓞 L₀) (𝓞 K) a) * ϖ ^ j + z ∈ v.asIdeal ^ (j + 1)
          refine Ideal.add_mem _ ?_ hz
          rw [pow_succ']
          exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow (uniformizer_mem v) j)
    -- `Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal = v.asIdeal ^ (v.relE (algebraMap L₀ K))`
    have hmap_v0 : Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal =
        v.asIdeal ^ v.relE (algebraMap L₀ K) := by
      set Iv0 := Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal
      have hIv0_ne : Iv0 ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v₀.ne_bot
      have hv_ne : v.asIdeal ^ v.relE (algebraMap L₀ K) ≠ ⊥ := pow_ne_zero _ v.ne_bot
      suffices hfac : UniqueFactorizationMonoid.normalizedFactors Iv0 =
          UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ v.relE (algebraMap L₀ K)) by
        rw [← Ideal.prod_normalizedFactors_eq_self hIv0_ne,
          ← Ideal.prod_normalizedFactors_eq_self hv_ne, hfac]
      ext P
      by_cases hP_irr : Irreducible P
      · have hnormP : normalize P = P := normalize_eq P
        have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr)
        have hP_ne : P ≠ ⊥ := hP_irr.ne_zero
        let w : FinPlace K := ⟨P, hP_prime, hP_ne⟩
        by_cases hwv : w = v
        · have hPv : P = v.asIdeal := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hwv
          subst hPv
          rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v₀.asIdeal v.asIdeal hIv0_ne,
            UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr, hnormP,
            Multiset.count_singleton_self, mul_one]
          rfl
        · have hPv : P ≠ v.asIdeal := fun h => hwv (IsDedekindDomain.HeightOneSpectrum.ext h)
          have hP_ndvd : ¬ P ∣ Iv0 := by
            intro hdvd
            have hle : Iv0 ≤ P := Ideal.dvd_iff_le.mp hdvd
            have hcom_le : v₀.asIdeal ≤ (w.comap (algebraMap L₀ K)).asIdeal := fun x hx =>
              hle (Ideal.mem_map_of_mem _ hx)
            have hcom_eq : w.comap (algebraMap L₀ K) = v₀ := by
              apply IsDedekindDomain.HeightOneSpectrum.ext
              exact (v₀.isMaximal.eq_of_le (w.comap (algebraMap L₀ K)).isMaximal.ne_top hcom_le).symm
            exact hwv (huniq w hcom_eq)
          rw [← hnormP,
            ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP_irr hIv0_ne,
            multiplicity_eq_zero_of_not_dvd hP_ndvd,
            UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
            UniqueFactorizationMonoid.normalizedFactors_irreducible
              ((Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible),
            normalize_eq v.asIdeal, hnormP, Multiset.count_singleton, ite_eq_right hPv, mul_zero]
      · rw [Multiset.count_eq_zero.mpr (fun h => hP_irr (UniqueFactorizationMonoid.irreducible_of_normalized_factor P h)),
          Multiset.count_eq_zero.mpr (fun h => hP_irr (UniqueFactorizationMonoid.irreducible_of_normalized_factor P h))]
    -- Apply Nakayama to `Q = 𝓞 K ⧸ N`
    let Q := 𝓞 K ⧸ N
    have hQ_fg : (⊤ : Submodule (𝓞 L₀) Q).FG :=
      Module.Finite.fg_top
    have hmap_le_smul : ∀ z ∈ Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal,
        z ∈ v₀.asIdeal • (⊤ : Submodule (𝓞 L₀) (𝓞 K)) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, rfl⟩
        have : algebraMap (𝓞 L₀) (𝓞 K) a = a • (1 : 𝓞 K) := by simp [Algebra.smul_def]
        rw [this]; exact Submodule.smul_mem_smul ha trivial
      · exact Submodule.zero_mem _
      · intro w₁ w₂ _ _ hw₁ hw₂; exact Submodule.add_mem _ hw₁ hw₂
      · intro d w _ hw
        refine Submodule.smul_induction_on hw ?_ ?_
        · intro a ha b _
          have : d • (a • b) = a • (d * b) := by
            change d * (algebraMap (𝓞 L₀) (𝓞 K) a * b) = algebraMap (𝓞 L₀) (𝓞 K) a * (d * b)
            ring
          rw [this]; exact Submodule.smul_mem_smul ha trivial
        · intro w₁ w₂ h1 h2
          rw [smul_add]; exact Submodule.add_mem _ h1 h2
    have hQ_le : (⊤ : Submodule (𝓞 L₀) Q) ≤ v₀.asIdeal • (⊤ : Submodule (𝓞 L₀) Q) := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hx : x ∈ N ⊔ (v.asIdeal ^ v.relE (algebraMap L₀ K)).restrictScalars (𝓞 L₀) :=
        (hN_sup _) ▸ trivial
      obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
      have hmk : Submodule.Quotient.mk (p := N) (n + y) = Submodule.Quotient.mk (p := N) y := by
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).mpr hn, zero_add]
      rw [hmk]
      have hy_map : y ∈ Ideal.map (algebraMap (𝓞 L₀) (𝓞 K)) v₀.asIdeal := hmap_v0.symm ▸ hy
      refine Submodule.smul_induction_on (hmap_le_smul y hy_map) ?_ ?_
      · intro a ha b _
        rw [Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem_smul ha trivial
      · intro w₁ w₂ h1 h2
        rw [Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ h1 h2
    obtain ⟨s, hs1, hs_ann⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul v₀.asIdeal ⊤ hQ_fg hQ_le
    have hs_not_mem : s ∉ v₀.asIdeal := fun hs =>
      v₀.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        have := Ideal.sub_mem _ hs hs1; simpa using this))
    have hs_cond : algebraMap (𝓞 L₀) (𝓞 K) s ∈ conductor (𝓞 L₀) ϖ := by
      rw [mem_conductor_iff]
      intro b
      have h0 := hs_ann (Submodule.Quotient.mk (p := N) b) trivial
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
      simpa [Algebra.smul_def, N] using h0
    intro hdvd
    exact hs_not_mem (Ideal.dvd_iff_le.mp hdvd hs_cond)
  -- Step 4: `conductor_mul_differentIdeal` relates `differentIdeal (𝓞 L₀) (𝓞 K)` to `(minpoly (𝓞 L₀) ϖ)'(ϖ)`
  have hϖ_top_alg : Algebra.adjoin L₀ {(algebraMap (𝓞 K) K ϖ)} = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (R := L₀) (ϖ : K)).isAlgebraic
    rw [hϖ_top] at h1
    exact h1.symm
  have hcond_diff := conductor_mul_differentIdeal (𝓞 L₀) L₀ K ϖ hϖ_top_alg
  set dϖ : 𝓞 K := Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L₀) ϖ))
  have hdϖ_ne : dϖ ≠ 0 := by
    intro h0
    have hbot : conductor (𝓞 L₀) ϖ * differentIdeal (𝓞 L₀) (𝓞 K) = ⊥ := by
      rw [hcond_diff, h0, Ideal.span_singleton_eq_bot]
    rcases mul_eq_zero.mp hbot with hc0 | hd0
    · exact hndvd_cond (hc0 ▸ dvd_zero _)
    · exact differentIdeal_ne_bot hd0
  have hmult_dϖ : multiplicity v.asIdeal (differentIdeal (𝓞 L₀) (𝓞 K)) =
      multiplicity v.asIdeal (Ideal.span {dϖ}) := by
    have hcond_ne : conductor (𝓞 L₀) ϖ ≠ ⊥ := fun h0 => hndvd_cond (h0 ▸ dvd_zero _)
    have hdiff_ne : differentIdeal (𝓞 L₀) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
    have hirr : Irreducible v.asIdeal :=
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    rw [← hcond_diff,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr (mul_ne_zero hcond_ne hdiff_ne),
      UniqueFactorizationMonoid.normalizedFactors_mul hcond_ne hdiff_ne,
      Multiset.count_add,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hcond_ne,
      ← UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hdiff_ne,
      multiplicity_eq_zero_of_not_dvd hndvd_cond, zero_add]
  -- Step 5: Compute `(dϖ : K) = ∏_{σ ∈ Gal(K/L₀), σ ≠ 1} (ϖ - σ ϖ)`
  have hminpoly_prod : (minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) K) =
      ∏ σ : Gal(K/L₀), (Polynomial.X - Polynomial.C (σ (ϖ : K))) := by
    have hmin_eq_K : minpoly (𝓞 L₀) (ϖ : K) = minpoly (𝓞 L₀) ϖ :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom (𝓞 L₀) (𝓞 K) K) RingOfIntegers.coe_injective ϖ
    have hmap_L0 : minpoly L₀ (ϖ : K) = (minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) L₀) := by
      rw [← hmin_eq_K]
      exact minpoly.isIntegrallyClosed_eq_field_fractions' L₀
        ((IsIntegral.of_finite (𝓞 L₀) ϖ).map (IsScalarTower.toAlgHom (𝓞 L₀) (𝓞 K) K))
    have hcomp_map : (minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) K) =
        (minpoly L₀ (ϖ : K)).map (algebraMap L₀ K) := by
      rw [hmap_L0, Polynomial.map_map]
      rfl
    rw [hcomp_map]
    -- `∏_{σ : Gal(K/L₀)} (X - σ ϖ)` divides and has same degree as `minpoly L₀ ϖ`, both monic!
    let P := ∏ σ : Gal(K/L₀), (Polynomial.X - Polynomial.C (σ (ϖ : K)))
    have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hmin_monic : ((minpoly L₀ (ϖ : K)).map (algebraMap L₀ K)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (ϖ : K))).map _
    have hroots_inj : Function.Injective (fun σ : Gal(K/L₀) => σ (ϖ : K)) := by
      intro σ₁ σ₂ h
      ext x
      have hx : x ∈ Algebra.adjoin L₀ {(algebraMap (𝓞 K) K ϖ)} := hϖ_top_alg ▸ trivial
      have hsub : Algebra.adjoin L₀ {(algebraMap (𝓞 K) K ϖ)} ≤
          (AlgHom.equalizer σ₁.toAlgHom σ₂.toAlgHom) := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact h
      exact hsub hx
    have hdvd_each : ∀ σ : Gal(K/L₀),
        (Polynomial.X - Polynomial.C (σ (ϖ : K))) ∣ (minpoly L₀ (ϖ : K)).map (algebraMap L₀ K) := by
      intro σ
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
      rw [minpoly.aeval, map_zero]
    have hP_dvd : P ∣ (minpoly L₀ (ϖ : K)).map (algebraMap L₀ K) := by
      refine Finset.prod_dvd_of_coprime ?_ (fun σ _ => hdvd_each σ)
      intro σ₁ _ σ₂ _ hne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hroots_inj h)))
    have hdeg_P : P.natDegree = Fintype.card Gal(K/L₀) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdeg_min : ((minpoly L₀ (ϖ : K)).map (algebraMap L₀ K)).natDegree = Fintype.card Gal(K/L₀) := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L₀ K).injective,
        ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (ϖ : K)),
        show IntermediateField.adjoin L₀ {(ϖ : K)} = ⊤ from hϖ_top,
        IntermediateField.finrank_top', ← IsGalois.card_aut_eq_finrank L₀ K,
        Nat.card_eq_fintype_card]
    have hdeg_eq : P.natDegree = ((minpoly L₀ (ϖ : K)).map (algebraMap L₀ K)).natDegree :=
      hdeg_P.trans hdeg_min.symm
    obtain ⟨q, hq⟩ := hP_dvd
    have hq_monic : q.Monic := hP_monic.of_mul_monic_left (hq ▸ hmin_monic)
    have hq_deg : q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hP_monic.ne_zero hq_monic.ne_zero] at hd
      omega
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_one, mul_one]
  have hdϖ_coe : (dϖ : K) = ∏ σ ∈ (Finset.univ : Finset Gal(K/L₀)).erase 1, ((ϖ : K) - σ (ϖ : K)) := by
    have h1 : (dϖ : K) = Polynomial.eval (ϖ : K)
        (Polynomial.derivative ((minpoly (𝓞 L₀) ϖ).map (algebraMap (𝓞 L₀) K))) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      change algebraMap (𝓞 K) K (Polynomial.aeval ϖ (Polynomial.derivative (minpoly (𝓞 L₀) ϖ))) = _
      rw [Polynomial.aeval_algebraMap_apply]
    rw [h1, hminpoly_prod]
    have hderiv := Polynomial.derivative_prod (s := (Finset.univ : Finset Gal(K/L₀)).val)
      (f := fun σ : Gal(K/L₀) => Polynomial.X - Polynomial.C (σ (ϖ : K)))
    change Polynomial.eval (ϖ : K)
      (Polynomial.derivative (Multiset.map (fun σ : Gal(K/L₀) => Polynomial.X - Polynomial.C (σ (ϖ : K)))
        (Finset.univ : Finset Gal(K/L₀)).val).prod) = _
    rw [hderiv]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one]
    change Polynomial.eval (ϖ : K)
      (∑ σ : Gal(K/L₀), ∏ τ ∈ (Finset.univ : Finset Gal(K/L₀)).erase σ,
        (Polynomial.X - Polynomial.C (τ (ϖ : K)))) = _
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (1 : Gal(K/L₀))]
    · rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun τ _ => by simp
    · intro σ _ hσ1
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hσ1.symm, Finset.mem_univ _⟩) ?_
      simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Step 6: Take `-Real.log (v.abv ·)` on both sides
  have hlog_dϖ : -Real.log (v.abv (dϖ : K)) =
      (multiplicity v.asIdeal (Ideal.span {dϖ}) : ℝ) * Real.log v.step := by
    have hval := v.intValuation_eq_exp_neg_multiplicity hdϖ_ne
    have habv : v.abv (dϖ : K) = v.step ^ (-(multiplicity v.asIdeal (Ideal.span {dϖ}) : ℤ)) := by
      rw [v.abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hval]
    rw [habv, Real.log_zpow, Int.cast_neg, Int.cast_natCast]
    ring
  have hterm_ne : ∀ σ ∈ (Finset.univ : Finset Gal(K/L₀)).erase 1,
      v.abv ((ϖ : K) - σ (ϖ : K)) ≠ 0 := by
    intro σ hσ h0
    have hne0 : (dϖ : K) ≠ 0 := by exact_mod_cast hdϖ_ne
    rw [hdϖ_coe] at hne0
    have hsub0 : (ϖ : K) - σ (ϖ : K) = 0 := v.abv.eq_zero.mp h0
    exact hne0 (Finset.prod_eq_zero hσ hsub0)
  have hsum_gal_L0 : ∑ σ ∈ (Finset.univ : Finset Gal(K/L₀)).erase 1,
      (-Real.log (v.abv ((ϖ : K) - σ (ϖ : K)))) = -Real.log (v.abv (dϖ : K)) := by
    rw [hdϖ_coe, map_prod, Real.log_prod hterm_ne, Finset.sum_neg_distrib]
  -- Match the sum over `Gal(K/L₀) \ {1}` with `∑ σ : Gal(K/ℚ), placeContactWeight v σ`
  let eI : I ≃* Gal(K/L₀) :=
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField I).symm).trans
      (IntermediateField.fixingSubgroupEquiv L₀)
  have heI_apply : ∀ (σ : I) (x : K), eI σ x = σ.1 x := fun _ _ => rfl
  rw [hmult_tower, hmult_dϖ, ← hlog_dϖ, ← hsum_gal_L0]
  have hfilter : ∑ σ : Gal(K/ℚ), placeContactWeight v σ =
      ∑ σ ∈ (Finset.univ : Finset Gal(K/ℚ)).filter (fun σ => σ ∈ I ∧ σ ≠ 1),
        (-Real.log (v.abv ((ϖ : K) - σ (ϖ : K)))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => rfl
  rw [hfilter]
  refine Finset.sum_bij (fun σ hσ => eI ⟨σ, (Finset.mem_filter.mp hσ).2.1⟩) ?_ ?_ ?_ ?_
  · intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h1
    apply hσ'.2
    have h2 : (⟨σ, hσ'.1⟩ : I) = 1 := eI.injective (h1.trans (map_one eI).symm)
    exact congrArg Subtype.val h2
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    exact congrArg Subtype.val (eI.injective h)
  · intro τ hτ
    have hτ1 : τ ≠ 1 := (Finset.mem_erase.mp hτ).1
    refine ⟨(eI.symm τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eI.symm τ).2, ?_⟩, ?_⟩
    · intro h1
      apply hτ1
      have : eI.symm τ = 1 := Subtype.ext h1
      simpa using congrArg eI this
    · exact eI.apply_symm_apply τ
  · intro σ hσ
    rfl

/-- Summing `placeWeight * ∑ σ, placeContactWeight v σ` over `pPlaces K p` recovers `differentVal p K`. -/
theorem sum_pPlaces_placeContactWeight_eq_differentVal [IsGalois ℚ K] (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight * (∑ σ : Gal(K/ℚ), placeContactWeight v σ) =
      differentVal p K := by
  have : Fact p.val.Prime := ⟨p.property⟩
  set D_id := differentIdeal ℤ (𝓞 K)
  have hD_ne : D_id ≠ ⊥ := differentIdeal_ne_bot
  have hstep_log : ∀ v ∈ pPlaces K p.val,
      v.place.weight * ((multiplicity v.asIdeal D_id : ℝ) * Real.log v.step) =
        ((v.f * multiplicity v.asIdeal D_id : ℕ) : ℝ) * Real.log p.val / (Module.finrank ℚ K : ℝ) := by
    intro v hv
    have hpv : v.resPrime.val = p.val := mem_pPlaces.mp hv
    have hv_log : Real.log v.step = Real.log p.val / (v.e : ℝ) := by
      have hpow := congrArg Real.log v.step_pow_e
      rw [Real.log_pow, hpv] at hpow
      have he_ne : (v.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
      exact eq_div_of_mul_eq he_ne (by linarith)
    have hwt : v.place.weight = ((v.e : ℝ) * (v.f : ℝ)) / (Module.finrank ℚ K : ℝ) := by
      simp [Place.weight, Place.deg_fin, FinPlace.deg]
    have he_ne : (v.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
    rw [hwt, hv_log]
    push_cast
    field_simp [he_ne]
  have hsum_step : ∑ v ∈ pPlaces K p.val,
      v.place.weight * (∑ σ : Gal(K/ℚ), placeContactWeight v σ) =
      ((∑ v ∈ pPlaces K p.val, v.f * multiplicity v.asIdeal D_id : ℕ) : ℝ) *
        Real.log p.val / (Module.finrank ℚ K : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [sum_placeContactWeight_eq_multiplicity_mul_log_step v]
    exact hstep_log v hv
  rw [hsum_step, differentVal_eq_factorization p K]
  congr 2
  -- Show `(NumberField.discr K).natAbs.factorization p.val = ∑ v ∈ pPlaces K p.val, v.f * multiplicity v.asIdeal D_id`
  norm_cast
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
  set nf := UniqueFactorizationMonoid.normalizedFactors D_id
  have hprod : Ideal.absNorm D_id = (nf.map Ideal.absNorm).prod := by
    rw [← map_multiset_prod Ideal.absNorm, Ideal.prod_normalizedFactors_eq_self hD_ne]
  have hfac_prod : (Ideal.absNorm D_id).factorization p.val =
      (nf.map (fun I => (Ideal.absNorm I).factorization p.val)).sum := by
    rw [hprod]
    have hne_all : ∀ I ∈ nf, Ideal.absNorm I ≠ 0 := by
      intro I hI
      have hI_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
      have hP_prime : I.IsPrime := Ideal.isPrime_of_prime
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hI_irr)
      let w : FinPlace K := ⟨I, hP_prime, hI_irr.ne_zero⟩
      have : Ideal.absNorm I = w.resPrime.val ^ w.f := w.absNorm_eq
      rw [this]
      exact pow_ne_zero _ w.resPrime.property.ne_zero
    clear hprod
    revert hne_all
    induction nf using Multiset.induction with
    | empty => intro _; simp
    | cons I s ih =>
      intro hne_all
      have hI_ne : Ideal.absNorm I ≠ 0 := hne_all I (Multiset.mem_cons_self I s)
      have hs_all : ∀ J ∈ s, Ideal.absNorm J ≠ 0 := fun J hJ =>
        hne_all J (Multiset.mem_cons_of_mem hJ)
      have hs_ne : (s.map Ideal.absNorm).prod ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        rw [Multiset.mem_map]
        rintro ⟨J, hJ, h0⟩
        exact hs_all J hJ h0
      rw [Multiset.map_cons, Multiset.prod_cons, Nat.factorization_mul hI_ne hs_ne,
        Finsupp.add_apply, ih hs_all, Multiset.map_cons, Multiset.sum_cons]
  rw [hfac_prod]
  -- Evaluate `(Ideal.absNorm I).factorization p.val` for each irreducible `I ∈ nf`
  have hterm_nf : ∀ I ∈ nf, (Ideal.absNorm I).factorization p.val =
      ∑ v ∈ pPlaces K p.val, if v.asIdeal = I then v.f else 0 := by
    intro I hI
    have hI_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have hI_prime : I.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hI_irr)
    let w : FinPlace K := ⟨I, hI_prime, hI_irr.ne_zero⟩
    have hw_norm : Ideal.absNorm I = w.resPrime.val ^ w.f := w.absNorm_eq
    rw [hw_norm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      w.resPrime.property.factorization, Finsupp.single_apply]
    by_cases hp_eq : w.resPrime.val = p.val
    · rw [ite_eq_left hp_eq, mul_one]
      have hw_mem : w ∈ pPlaces K p.val := mem_pPlaces.mpr hp_eq
      rw [Finset.sum_eq_single w]
      · simp [w]
      · intro v _ hvw
        exact ite_eq_right fun h => hvw (IsDedekindDomain.HeightOneSpectrum.ext h)
      · intro hnot; exact absurd hw_mem hnot
    · rw [ite_eq_right hp_eq, mul_zero]
      symm
      refine Finset.sum_eq_zero fun v hv => ite_eq_right fun h => ?_
      have hvw : v = w := IsDedekindDomain.HeightOneSpectrum.ext h
      exact hp_eq (hvw ▸ mem_pPlaces.mp hv)
  symm
  calc (nf.map (fun I => (Ideal.absNorm I).factorization p.val)).sum
      = (nf.map (fun I => ∑ v ∈ pPlaces K p.val, if v.asIdeal = I then v.f else 0)).sum := by
        congr 1
        exact Multiset.map_congr rfl hterm_nf
    _ = ∑ v ∈ pPlaces K p.val, (nf.map (fun I => if v.asIdeal = I then v.f else 0)).sum := by
        clear hterm_nf
        induction nf using Multiset.induction with
        | empty => simp
        | cons I s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Multiset.map_cons, Multiset.sum_cons]
    _ = ∑ v ∈ pPlaces K p.val, v.f * multiplicity v.asIdeal D_id := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcount : (nf.map (fun I => if v.asIdeal = I then v.f else 0)).sum =
            Multiset.count v.asIdeal nf * v.f := by
          clear hD_ne
          induction nf using Multiset.induction with
          | empty => simp
          | cons I s ih =>
            rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
            by_cases h : v.asIdeal = I
            · rw [ite_eq_left h, ite_eq_left h, add_mul, one_mul, add_comm]
            · rw [ite_eq_right h, ite_eq_right h, zero_add, add_zero]
        have hirr : Irreducible v.asIdeal :=
          (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
        have hmult_eq : Multiset.count v.asIdeal nf = multiplicity v.asIdeal D_id := by
          rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hirr hD_ne,
            normalize_eq]
        rw [hcount, hmult_eq, mul_comm]

/-- Genuine `BaseFieldData` for `E0 k` with true Galois group `Gal(E0 k / ℚ)`, all conjugates of
complex conjugation `conjAut k`, true finite places `pPlaces (E0 k) p`, true inertia subgroups,
true arithmetic Frobenii, and exact Fontaine/Neukirch ramification contact weights. -/
def baseFieldDataE0 (k : ℕ) : BaseFieldData where
  G := Gal(E0 k / ℚ)
  ConjIdx := Gal(E0 k / ℚ)
  conj := fun g => g⁻¹ * conjAut k * g
  conjWeight := fun _ => (Fintype.card Gal(E0 k / ℚ) : ℝ)⁻¹
  conjWeight_nonneg := fun _ => by positivity
  conjWeight_sum := by
    have hpos : (0 : ℝ) < Fintype.card Gal(E0 k / ℚ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    simp [Finset.sum_const, nsmul_eq_mul]
  conj_sq := fun g => by
    calc (g⁻¹ * conjAut k * g) * (g⁻¹ * conjAut k * g)
        = g⁻¹ * (conjAut k * conjAut k) * g := by group
      _ = g⁻¹ * 1 * g := by rw [conjAut_invol k]
      _ = 1 := by group
  conj_ne_one := fun g h => by
    have h1 : conjAut k = 1 := by
      have h2 := congrArg (fun x => g * x * g⁻¹) h
      simpa [mul_assoc] using h2
    have hi := congrArg (fun (f : E0 k ≃ₐ[ℚ] E0 k) => f (i0 k)) h1
    rw [conjAut_i0, AlgEquiv.one_apply] at hi
    have h2i : (2 : ℂ) * Complex.I = 0 := by
      have hc := congrArg Subtype.val hi
      change -Complex.I = Complex.I at hc
      linear_combination -hc
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2i
  PlaceIdx := fun p => ↥(pPlaces (E0 k) p)
  placeWeight := fun _ v => v.1.place.weight
  placeWeight_nonneg := fun _ v => by unfold Place.weight; positivity
  placeWeight_sum := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    have h := sum_weight_pPlaces (K := E0 k) p
    rw [Finset.sum_coe_sort (pPlaces (E0 k) p) (fun v => v.place.weight)]
    exact h
  place := fun p v => {
    inertia := inertiaSubgroup v.1
    frob := OAI.NumberTheory.Beal.frob v.1
    contactWeight := placeContactWeight v.1
    contactWeight_nonneg := placeContactWeight_nonneg v.1
    contactWeight_symm := placeContactWeight_symm v.1
    contactWeight_outside := placeContactWeight_outside v.1
  }
  ramifiedPrimes := (NumberField.discr (E0 k)).natAbs.primeFactors
  unramified_outside := fun p hp v => by
    have hp_prime : p.Prime := by
      rw [← mem_pPlaces.mp v.2]
      exact v.1.resPrime.property
    have hndvd_nat : ¬ p ∣ (NumberField.discr (E0 k)).natAbs := by
      intro hdvd
      exact hp (Nat.mem_primeFactors.mpr
        ⟨hp_prime, hdvd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero (E0 k))⟩)
    have hndvd : ¬ (v.1.resPrime.val : ℤ) ∣ NumberField.discr (E0 k) := by
      rw [mem_pPlaces.mp v.2]
      intro hdvd
      exact hndvd_nat (Int.natCast_dvd.mp hdvd)
    exact inertiaSubgroup_eq_bot_of_not_dvd_discr hndvd

lemma not_mem_ramifiedPrimes_E0_iff (k M : ℕ) (hM : M.Prime) :
    M ∉ (baseFieldDataE0 k).ramifiedPrimes ↔ ¬ (M : ℤ) ∣ NumberField.discr (E0 k) := by
  simp only [baseFieldDataE0, Nat.mem_primeFactors, not_and, Int.natCast_dvd]
  constructor
  · intro h hdvd
    exact h hM hdvd (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero (E0 k)))
  · intro h _ hdvd _
    exact h hdvd

/-- Exact identity: the global discriminant `D_E` of `(baseFieldDataE0 k).adjoinCyclotomic M`
equals the true logarithmic root discriminant `log |discr (EM k M)| / [EM k M : ℚ]`. -/
theorem D_E_adjoinCyclotomic_E0_eq_logRootDiscr (k : ℕ) {M : ℕ}
    (hM : M.Prime) (hodd : M ≠ 2) (hu : M ∉ (baseFieldDataE0 k).ramifiedPrimes) :
    D_E ((baseFieldDataE0 k).adjoinCyclotomic M hM hodd hu) =
      Real.log |(NumberField.discr (EM k M) : ℝ)| / (Module.finrank ℚ (EM k M) : ℝ) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have : Fact M.Prime := ⟨hM⟩
  have h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k) :=
    (not_mem_ramifiedPrimes_E0_iff k M hM).mp hu
  rw [logRootDiscr_EM k hM h_unram]
  set F₀ := baseFieldDataE0 k
  set F := F₀.adjoinCyclotomic M hM hodd hu
  unfold D_E
  have hram : F.ramifiedPrimes = insert M F₀.ramifiedPrimes := rfl
  rw [hram, Finset.sum_insert hu, ite_eq_left hM]
  -- Evaluate the `M`-term
  have hM_term : (∑ v : F.PlaceIdx M, F.placeWeight M v *
      ∑ σ : F.G, (F.place M v).contactWeight σ) =
      ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
    have hcontact_sum : ∀ v : F.PlaceIdx M,
        ∑ σ : F.G, (F.place M v).contactWeight σ =
          ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
      intro v
      have hterm : ∀ σ : F₀.G × (ZMod M)ˣ,
          (F.place M v).contactWeight σ =
            if σ.1 = 1 ∧ σ.2 ≠ 1 then Real.log (M : ℝ) / ((M : ℝ) - 1) else 0 := fun σ => by
        dsimp only [F, BaseFieldData.adjoinCyclotomic]
        rw [dite_eq_left rfl]
        rfl
      change ∑ σ : F₀.G × (ZMod M)ˣ, (F.place M v).contactWeight σ = _
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (1 : F₀.G)]
      · simp only [true_and, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
        have hcard_ne1 : ((Finset.univ : Finset (ZMod M)ˣ).filter (fun u => u ≠ 1)).card = M - 2 := by
          have hcard_all : Fintype.card (ZMod M)ˣ = M - 1 := by
            rw [ZMod.card_units_eq_totient, Nat.totient_prime hM]
          have herase : (Finset.univ : Finset (ZMod M)ˣ).filter (fun u => u ≠ 1) =
              Finset.univ.erase 1 := by ext u; simp [and_comm]
          rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_all]
          omega
        rw [hcard_ne1]
        have hM2 : 2 ≤ M := hM.two_le
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        rw [hM1]
        ring
      · intro g _ hg
        simp [hg]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hcontact_sum, ← Finset.sum_mul]
    have hsum1 : ∑ v : F.PlaceIdx M, F.placeWeight M v = 1 := F.placeWeight_sum M hM
    rw [hsum1, one_mul]
  -- Evaluate the `F₀.ramifiedPrimes` sum
  have hbase_sum : (∑ p ∈ F₀.ramifiedPrimes, if p.Prime then
      ∑ v : F.PlaceIdx p, F.placeWeight p v * ∑ σ : F.G, (F.place p v).contactWeight σ
      else 0) =
      Real.log |(NumberField.discr (E0 k) : ℝ)| / (Module.finrank ℚ (E0 k) : ℝ) := by
    rw [← sum_differentVal_eq_logRootDiscr (E0 k),
      ← Finset.sum_attach F₀.ramifiedPrimes]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_ne_M : p.1 ≠ M := fun h => hu (h ▸ p.2)
    rw [ite_eq_left hp_prime]
    have hinner : ∀ v : F₀.PlaceIdx p.1,
        ∑ σ : F.G, (F.place p.1 v).contactWeight σ =
          ∑ σ₁ : F₀.G, (F₀.place p.1 v).contactWeight σ₁ := by
      intro v
      have hterm : ∀ σ : F₀.G × (ZMod M)ˣ,
          (F.place p.1 v).contactWeight σ =
            if σ.2 = 1 then (F₀.place p.1 v).contactWeight σ.1 else 0 := fun σ => by
        dsimp only [F, BaseFieldData.adjoinCyclotomic]
        rw [dite_eq_right hp_ne_M]
      change ∑ σ : F₀.G × (ZMod M)ˣ, (F.place p.1 v).contactWeight σ = _
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ (1 : (ZMod M)ˣ)]
      simp
    change ∑ v : F₀.PlaceIdx p.1, F₀.placeWeight p.1 v *
        (∑ σ : F.G, (F.place p.1 v).contactWeight σ) = _
    simp_rw [hinner]
    change ∑ v : ↥(pPlaces (E0 k) p.1), v.1.place.weight *
        (∑ σ : Gal(E0 k / ℚ), placeContactWeight v.1 σ) =
      differentVal (⟨p.1, hp_prime⟩ : Nat.Primes) (E0 k)
    rw [Finset.sum_coe_sort (pPlaces (E0 k) p.1)
      (fun v => v.place.weight * ∑ σ : Gal(E0 k / ℚ), placeContactWeight v σ)]
    exact sum_pPlaces_placeContactWeight_eq_differentVal ⟨p.1, hp_prime⟩
  rw [hM_term, hbase_sum, add_comm]

/-- Canonical identification `Gal(EM k M / ℚ) ≃* ((baseFieldDataE0 k).adjoinCyclotomic M ...).G`. -/
def galEMEquivF (k : ℕ) {M : ℕ} (hM : M.Prime) (hodd : M ≠ 2)
    (hu : M ∉ (baseFieldDataE0 k).ramifiedPrimes) :
    Gal(EM k M / ℚ) ≃* ((baseFieldDataE0 k).adjoinCyclotomic M hM hodd hu).G :=
  galEMEquiv k hM ((not_mem_ramifiedPrimes_E0_iff k M hM).mp hu)

lemma card_F_G_eq_finrank_EM (k : ℕ) {M : ℕ} (hM : M.Prime) (hodd : M ≠ 2)
    (hu : M ∉ (baseFieldDataE0 k).ramifiedPrimes) :
    Fintype.card ((baseFieldDataE0 k).adjoinCyclotomic M hM hodd hu).G =
      Module.finrank ℚ (EM k M) := by
  rw [← Fintype.card_congr (galEMEquivF k hM hodd hu).toEquiv,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

end BaseFieldSection

/-! ## Section 3 · Archimedean, Contact, and Mass Comparison Lemmas -/

section ArchimedeanComparisons

open MeasureTheory _root_.TwoBand.Archimedean

/-- Finite linear combination of half-open interval indicators. -/
def stepFn {N : ℕ} (ℓ r : Fin N → ℝ) (a : Fin N → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin N, Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => a i) u

lemma isStepProfile_stepFn {N : ℕ} (ℓ r : Fin N → ℝ) (hpos : ∀ i, 0 < ℓ i)
    (hlt : ∀ i, ℓ i < r i) (a : Fin N → ℝ) :
    IsStepProfile (fun u => (stepFn ℓ r a u : ℂ)) := by
  have heq : (fun u => (stepFn ℓ r a u : ℂ)) =
      fun u => ∑ i : Fin N, (a i : ℂ) * Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => (1 : ℂ)) u := by
    ext u
    simp only [stepFn, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (ℓ i) (r i) <;> simp [hu]
  rw [heq]
  exact IsStepProfile.finset_sum Finset.univ fun i _ =>
    (IsStepProfile.indicator_Ico (hpos i) (hlt i) 1).smul (a i : ℂ)

lemma archSameInner_stepFn_re {N : ℕ} (ℓ r : Fin N → ℝ)
    (hpos : ∀ i, 0 < ℓ i) (hlt : ∀ i, ℓ i < r i)
    (hdisj : ∀ i j : Fin N, i ≠ j → r i ≤ ℓ j ∨ r j ≤ ℓ i) (a : Fin N → ℝ) :
    (1 / 2 : ℝ) * (archSameInner (fun u => (stepFn ℓ r a u : ℂ))
      (fun u => (stepFn ℓ r a u : ℂ))).re =
    (∑ i : Fin N, archDiagCoeff (ℓ i) (r i) * (a i) ^ 2) -
    (1 / 4 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      if i = j then 0
      else a i * a j * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                  (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
  let indC : Fin N → ℝ → ℂ := fun i => Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => (1 : ℂ))
  have hind_step : ∀ i, IsStepProfile (indC i) :=
    fun i => IsStepProfile.indicator_Ico (hpos i) (hlt i) 1
  have hfun : (fun u => (stepFn ℓ r a u : ℂ)) = fun u => ∑ i : Fin N, (a i : ℂ) * indC i u := by
    ext u
    simp only [stepFn, indC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (ℓ i) (r i) <;> simp [hu]
  have hleft : ∀ (S : Finset (Fin N)) (f : ℝ → ℂ), IsStepProfile f →
      archSameInner (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) f =
        ∑ i ∈ S, (a i : ℂ) * archSameInner (indC i) f := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := archSameInner_smul_left (0 : ℂ) (fun _ => (0 : ℂ)) f
      simpa using this
    | @insert x S hx ih =>
      have hstepS : IsStepProfile (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) :=
        IsStepProfile.finset_sum S fun i _ => (hind_step i).smul _
      have heq : (fun u => ∑ i ∈ insert x S, (a i : ℂ) * indC i u) =
          fun u => (a x : ℂ) * indC x u + ∑ i ∈ S, (a i : ℂ) * indC i u := by
        ext u; exact Finset.sum_insert hx
      rw [heq, archSameInner_add_left ((hind_step x).smul _) hstepS hf,
        archSameInner_smul_left, ih, Finset.sum_insert hx]
  have hright : ∀ (i : Fin N) (S : Finset (Fin N)),
      archSameInner (indC i) (fun u => ∑ j ∈ S, (a j : ℂ) * indC j u) =
        ∑ j ∈ S, (a j : ℂ) * archSameInner (indC i) (indC j) := by
    intro i S
    rw [← archSameInner_conj_symm, hleft S (indC i) (hind_step i), star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      archSameInner_conj_symm, mul_comm]
  have hstep_all : IsStepProfile (fun u => ∑ i : Fin N, (a i : ℂ) * indC i u) :=
    IsStepProfile.finset_sum Finset.univ fun i _ => (hind_step i).smul _
  rw [hfun, hleft Finset.univ _ hstep_all]
  simp_rw [hright _ Finset.univ, Finset.mul_sum, Complex.re_sum]
  have hre : ∀ i j : Fin N,
      ((a i : ℂ) * ((a j : ℂ) * archSameInner (indC i) (indC j))).re =
        a i * a j * (archSameInner (indC i) (indC j)).re := fun i j => by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [hre]
  have hdiag : ∀ i : Fin N,
      (archSameInner (indC i) (indC i)).re = 2 * archDiagCoeff (ℓ i) (r i) := fun i => by
    rw [archSameInner_indicator_Ico_self (hpos i) (hlt i), Complex.ofReal_re]
    unfold archDiagCoeff; ring
  have hoff : ∀ i j : Fin N, i ≠ j →
      (archSameInner (indC i) (indC j)).re =
        -(1 / 2 : ℝ) * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                  (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := fun i j hij =>
    archSameInner_indicator_Ico_disjoint (hpos i) (hlt i) (hpos j) (hlt j) (hdisj i j hij)
  have hsplit : ∀ i : Fin N,
      (∑ j : Fin N, a i * a j * (archSameInner (indC i) (indC j)).re) =
        2 * archDiagCoeff (ℓ i) (r i) * (a i) ^ 2 -
        (1 / 2 : ℝ) * ∑ j : Fin N,
          if i = j then 0
          else a i * a j * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                      (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    have herase : ∑ j ∈ Finset.univ.erase i, a i * a j * (archSameInner (indC i) (indC j)).re =
        -(1 / 2 : ℝ) * ∑ j : Fin N,
          if i = j then 0
          else a i * a j * sameKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                      (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [ite_eq_right hij, hoff i j hij]
      ring
    rw [herase]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin N, 2 * archDiagCoeff (ℓ i) (r i) * a i ^ 2 =
      2 * ∑ i : Fin N, archDiagCoeff (ℓ i) (r i) * a i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← Finset.mul_sum]
  have h3 : ∑ x : Fin N, ∑ x_1 : Fin N,
        (1 / 4 : ℝ) * (if x = x_1 then (0 : ℝ)
         else a x * a x_1 * sameKernel (recipBand (ℓ x) (r x) (hpos x) (hlt x))
                                       (recipBand (ℓ x_1) (r x_1) (hpos x_1) (hlt x_1))) =
      (1 / 4 : ℝ) * (∑ x : Fin N, ∑ x_1 : Fin N,
        if x = x_1 then (0 : ℝ)
        else a x * a x_1 * sameKernel (recipBand (ℓ x) (r x) (hpos x) (hlt x))
                                      (recipBand (ℓ x_1) (r x_1) (hpos x_1) (hlt x_1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
  rw [h3]
  ring

lemma C_P_form_eq_half_archSameInner {N : ℕ} (P : CorePartition N) (a : Fin N → ℝ) :
    C_P_form P a (fun _ => ()) =
      (1 / 2 : ℝ) * (archSameInner (fun u => (stepFn P.ℓ P.r a u : ℂ))
        (fun u => (stepFn P.ℓ P.r a u : ℂ))).re := by
  rw [archSameInner_stepFn_re P.ℓ P.r P.ℓ_pos (fun i => (P.hcore i).2.1) P.hdisj a]
  unfold C_P_form
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

lemma archDiagCoeff_eq_H_arch {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    archDiagCoeff a b =
      (1 / 2 : ℝ) *
        (intervalMass a b * H_arch (b / a) -
          (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * intervalMass a b) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu : 1 < b / a := (one_lt_div ha).mpr hab
  have hu1 : 0 < b / a - 1 := sub_pos.mpr hu
  have hmass : intervalMass a b = 1 / a - 1 / b := R_int_eq ha hb
  have hm_pos : 0 < 1 / a - 1 / b := sub_pos.mpr ((one_div_lt_one_div hb ha).mpr hab)
  have hratio : (b / a) / (b / a - 1) = (1 / a) / (1 / a - 1 / b) := by
    field_simp [ha.ne', hb.ne', hba.ne']
  have hlog1 : Real.log ((b / a) / (b / a - 1)) = Real.log (1 / a) - Real.log (1 / a - 1 / b) := by
    rw [hratio, Real.log_div (one_div_pos.mpr ha).ne' hm_pos.ne']
  have hlog2 : Real.log (b / a) = Real.log (1 / a) - Real.log (1 / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div one_ne_zero ha.ne', Real.log_div one_ne_zero hb.ne',
      Real.log_one]
    ring
  have hcoeff : (1 / a - 1 / b) / (b / a - 1) = 1 / b := by
    field_simp [ha.ne', hb.ne', hba.ne']
  unfold archDiagCoeff H_arch
  rw [hmass, hlog1, hlog2]
  have hmul : (1 / a - 1 / b) * ((Real.log (1 / a) - Real.log (1 / b)) / (b / a - 1)) =
      (1 / b) * (Real.log (1 / a) - Real.log (1 / b)) := by
    rw [← mul_div_assoc, mul_comm (1 / a - 1 / b), mul_div_assoc, hcoeff]
    ring
  linarith [hmul]

/-- Exact archimedean mark bound for any `q : Partition17`:
`C_P_form q.core q.orders (fun _ => ()) ≤ C_P_diag`. -/
theorem C_P_form_le_C_P_diag (q : Partition17) :
    C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ()) ≤ C_P_diag := by
  have hstep_q : stepFn q.core.ℓ q.core.r (fun i => (q.orders i : ℝ)) = aProfile := q.mark_eq
  let ℓ₃ : Fin 3 → ℝ := ![2 / 5, 4 / 5, 3 / 2]
  let r₃ : Fin 3 → ℝ := ![4 / 5, 3 / 2, 9 / 5]
  let a₃ : Fin 3 → ℝ := ![1, 2, 1]
  have hpos₃ : ∀ i : Fin 3, 0 < ℓ₃ i := by
    intro i; fin_cases i <;> norm_num [ℓ₃]
  have hlt₃ : ∀ i : Fin 3, ℓ₃ i < r₃ i := by
    intro i; fin_cases i <;> norm_num [ℓ₃, r₃]
  have hdisj₃ : ∀ i j : Fin 3, i ≠ j → r₃ i ≤ ℓ₃ j ∨ r₃ j ≤ ℓ₃ i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [ℓ₃, r₃]
  have hstep₃ : stepFn ℓ₃ r₃ a₃ = aProfile := by
    ext u
    simp only [stepFn, Fin.sum_univ_three, ℓ₃, r₃, a₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, aProfile]
    by_cases h1 : u < 2 / 5
    · have ha : u ∉ Set.Ico (2 / 5 : ℝ) (4 / 5) := fun h => by linarith [h.1]
      have hb : u ∉ Set.Ico (4 / 5 : ℝ) (3 / 2) := fun h => by linarith [h.1]
      have hc : u ∉ Set.Ico (3 / 2 : ℝ) (9 / 5) := fun h => by linarith [h.1]
      have hd : u ∉ Set.Ico (2 / 5 : ℝ) (9 / 5) := fun h => by linarith [h.1]
      simp [ha, hb, hc, hd]
    · by_cases h2 : u < 4 / 5
      · have ha : u ∈ Set.Ico (2 / 5 : ℝ) (4 / 5) := ⟨not_lt.mp h1, h2⟩
        have hb : u ∉ Set.Ico (4 / 5 : ℝ) (3 / 2) := fun h => by linarith [h.1]
        have hc : u ∉ Set.Ico (3 / 2 : ℝ) (9 / 5) := fun h => by linarith [h.1]
        have hd : u ∈ Set.Ico (2 / 5 : ℝ) (9 / 5) := ⟨not_lt.mp h1, by linarith⟩
        simp [ha, hb, hc, hd]
      · by_cases h3 : u < 3 / 2
        · have ha : u ∉ Set.Ico (2 / 5 : ℝ) (4 / 5) := fun h => by linarith [h.2]
          have hb : u ∈ Set.Ico (4 / 5 : ℝ) (3 / 2) := ⟨not_lt.mp h2, h3⟩
          have hc : u ∉ Set.Ico (3 / 2 : ℝ) (9 / 5) := fun h => by linarith [h.1]
          have hd : u ∈ Set.Ico (2 / 5 : ℝ) (9 / 5) := ⟨by linarith, by linarith⟩
          simp [ha, hb, hc, hd]; norm_num
        · by_cases h4 : u < 9 / 5
          · have ha : u ∉ Set.Ico (2 / 5 : ℝ) (4 / 5) := fun h => by linarith [h.2]
            have hb : u ∉ Set.Ico (4 / 5 : ℝ) (3 / 2) := fun h => by linarith [h.2]
            have hc : u ∈ Set.Ico (3 / 2 : ℝ) (9 / 5) := ⟨not_lt.mp h3, h4⟩
            have hd : u ∈ Set.Ico (2 / 5 : ℝ) (9 / 5) := ⟨by linarith, h4⟩
            simp [ha, hb, hc, hd]
          · have ha : u ∉ Set.Ico (2 / 5 : ℝ) (4 / 5) := fun h => by linarith [h.2]
            have hb : u ∉ Set.Ico (4 / 5 : ℝ) (3 / 2) := fun h => by linarith [h.2]
            have hc : u ∉ Set.Ico (3 / 2 : ℝ) (9 / 5) := fun h => by linarith [h.2]
            have hd : u ∉ Set.Ico (2 / 5 : ℝ) (9 / 5) := fun h => by linarith [h.2]
            simp [ha, hb, hc, hd]
  rw [C_P_form_eq_half_archSameInner, hstep_q, ← hstep₃,
    archSameInner_stepFn_re ℓ₃ r₃ hpos₃ hlt₃ hdisj₃ a₃]
  have hoff_nn : 0 ≤ (1 / 4 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      if i = j then 0
      else a₃ i * a₃ j * sameKernel (recipBand (ℓ₃ i) (r₃ i) (hpos₃ i) (hlt₃ i))
                                    (recipBand (ℓ₃ j) (r₃ j) (hpos₃ j) (hlt₃ j)) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases h : i = j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      refine mul_nonneg (mul_nonneg (by fin_cases i <;> norm_num [a₃])
        (by fin_cases j <;> norm_num [a₃])) (sameKernel_nonneg_of_disjoint ?_)
      rcases hdisj₃ i j h with h12 | h21
      · right; simp only [recipBand]
        exact (one_div_le_one_div (hpos₃ j) ((hpos₃ i).trans (hlt₃ i))).mpr h12
      · left; simp only [recipBand]
        exact (one_div_le_one_div (hpos₃ i) ((hpos₃ j).trans (hlt₃ j))).mpr h21
  have hdiag_eq : (∑ i : Fin 3, archDiagCoeff (ℓ₃ i) (r₃ i) * (a₃ i) ^ 2) = C_P_exact := by
    simp only [Fin.sum_univ_three, ℓ₃, r₃, a₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [archDiagCoeff_eq_H_arch (by norm_num) (by norm_num),
      archDiagCoeff_eq_H_arch (by norm_num) (by norm_num),
      archDiagCoeff_eq_H_arch (by norm_num) (by norm_num)]
    have hmass_sum : intervalMass (2 / 5) (4 / 5) + 4 * intervalMass (4 / 5) (3 / 2) +
        intervalMass (3 / 2) (9 / 5) =
        intervalMass (2 / 5) (9 / 5) + 3 * intervalMass (4 / 5) (3 / 2) := by
      rw [R_int_eq (by norm_num) (by norm_num), R_int_eq (by norm_num) (by norm_num),
        R_int_eq (by norm_num) (by norm_num), R_int_eq (by norm_num) (by norm_num)]
      norm_num
    unfold C_P_exact C_P_diag
    linear_combination -(1 / 2 : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * hmass_sum
  linarith [C_P_exact_le_diag]

lemma archSumInner_stepFn_re {N : ℕ} (ℓ r : Fin N → ℝ)
    (hpos : ∀ i, 0 < ℓ i) (hlt : ∀ i, ℓ i < r i) (a : Fin N → ℝ) :
    (1 / 2 : ℝ) * (archSumInner (fun u => (stepFn ℓ r a u : ℂ))
      (fun u => (stepFn ℓ r a u : ℂ))).re =
    (1 / 4 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      a i * a j * conjKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                             (recipBand (ℓ j) (r j) (hpos j) (hlt j)) := by
  let indC : Fin N → ℝ → ℂ := fun i => Set.indicator (Set.Ico (ℓ i) (r i)) (fun _ => (1 : ℂ))
  have hind_step : ∀ i, IsStepProfile (indC i) :=
    fun i => IsStepProfile.indicator_Ico (hpos i) (hlt i) 1
  have hfun : (fun u => (stepFn ℓ r a u : ℂ)) = fun u => ∑ i : Fin N, (a i : ℂ) * indC i u := by
    ext u
    simp only [stepFn, indC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (ℓ i) (r i) <;> simp [hu]
  have hleft : ∀ (S : Finset (Fin N)) (f : ℝ → ℂ), IsStepProfile f →
      archSumInner (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) f =
        ∑ i ∈ S, (a i : ℂ) * archSumInner (indC i) f := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := archSumInner_smul_left (0 : ℂ) (fun _ => (0 : ℂ)) f
      simpa using this
    | @insert x S hx ih =>
      have hstepS : IsStepProfile (fun u => ∑ i ∈ S, (a i : ℂ) * indC i u) :=
        IsStepProfile.finset_sum S fun i _ => (hind_step i).smul _
      have heq : (fun u => ∑ i ∈ insert x S, (a i : ℂ) * indC i u) =
          fun u => (a x : ℂ) * indC x u + ∑ i ∈ S, (a i : ℂ) * indC i u := by
        ext u; exact Finset.sum_insert hx
      rw [heq, archSumInner_add_left ((hind_step x).smul _) hstepS hf,
        archSumInner_smul_left, ih, Finset.sum_insert hx]
  have hright : ∀ (i : Fin N) (S : Finset (Fin N)),
      archSumInner (indC i) (fun u => ∑ j ∈ S, (a j : ℂ) * indC j u) =
        ∑ j ∈ S, (a j : ℂ) * archSumInner (indC i) (indC j) := by
    intro i S
    rw [← archSumInner_conj_symm, hleft S (indC i) (hind_step i), star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      archSumInner_conj_symm, mul_comm]
  have hstep_all : IsStepProfile (fun u => ∑ i : Fin N, (a i : ℂ) * indC i u) :=
    IsStepProfile.finset_sum Finset.univ fun i _ => (hind_step i).smul _
  rw [hfun, hleft Finset.univ _ hstep_all]
  simp_rw [hright _ Finset.univ, Finset.mul_sum, Complex.re_sum]
  have hre : ∀ i j : Fin N,
      ((a i : ℂ) * ((a j : ℂ) * archSumInner (indC i) (indC j))).re =
        (1 / 2 : ℝ) * (a i * a j * conjKernel (recipBand (ℓ i) (r i) (hpos i) (hlt i))
                                              (recipBand (ℓ j) (r j) (hpos j) (hlt j))) := fun i j => by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, archSumInner_indicator_Ico (hpos i) (hlt i) (hpos j) (hlt j)]
    ring
  simp_rw [hre, ← Finset.mul_sum]
  ring

lemma D_P_plus_eq_half_archSumInner {N : ℕ} (P : CorePartition N) (a : Fin N → ℝ) :
    D_P_plus P a =
      (1 / 2 : ℝ) * (archSumInner (fun u => (stepFn P.ℓ P.r a u : ℂ))
        (fun u => (stepFn P.ℓ P.r a u : ℂ))).re :=
  (archSumInner_stepFn_re P.ℓ P.r P.ℓ_pos (fun i => (P.hcore i).2.1) a).symm

/-- 1D reciprocal substitution `s = 1 / z`:
`∫ s in (1/b)..(1/a), g s = ∫ z in a..b, g (1 / z) / z^2`. -/
private lemma intervalIntegral_recip_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (1 / b) (1 / a))) :
    (∫ s in (1 / b)..(1 / a), g s) = ∫ z in a..b, g (1 / z) / z ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have h1 : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => x⁻¹) (-(z ^ 2)⁻¹) z := by
    intro z hz
    rw [Set.uIcc_of_le hab.le] at hz
    have hz_ne : z ≠ 0 := (lt_of_lt_of_le ha hz.1).ne'
    simpa [sq] using hasDerivAt_inv hz_ne
  have hcont_deriv : ContinuousOn (fun z : ℝ => -(z ^ 2)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2) fun z hz => ?_)
    rw [Set.uIcc_of_le hab.le] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have himage : (fun x : ℝ => x⁻¹) '' Set.uIcc a b ⊆ Set.Icc (1 / b) (1 / a) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.uIcc_of_le hab.le] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
    exact ⟨by simpa [one_div] using (inv_le_inv₀ hb hz_pos).mpr hz.2,
           by simpa [one_div] using (inv_le_inv₀ hz_pos ha).mpr hz.1⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' h1 hcont_deriv (hg.mono himage)
  rw [intervalIntegral.integral_symm (b⁻¹) (a⁻¹)] at hsub
  dsimp only [Function.comp_def] at hsub
  simp only [one_div]
  have hneg : ∫ z in a..b, g z⁻¹ * -(z ^ 2)⁻¹ = -(∫ z in a..b, g z⁻¹ / z ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => by ring
  linarith [hsub, hneg]

lemma conjKernel_recipBand_eq_doubleIntegral {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) :
    conjKernel (recipBand a₁ b₁ ha₁ hab₁) (recipBand a₂ b₂ ha₂ hab₂) =
      ∫ z in a₁..b₁, ∫ z' in a₂..b₂, 1 / ((z + z') * z * z') := by
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  rw [conjKernel_eq_doubleIntegral]
  simp only [recipBand]
  have hinner : ∀ s ∈ Set.Icc (1 / b₁) (1 / a₁),
      (∫ t in (1 / b₂)..(1 / a₂), (s + t)⁻¹) =
        ∫ z' in a₂..b₂, (s + 1 / z')⁻¹ / z' ^ 2 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1
    refine intervalIntegral_recip_sub ha₂ hab₂ ?_
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht => ?_
    exact (add_pos hs_pos (lt_of_lt_of_le (one_div_pos.mpr hb₂) ht.1)).ne'
  have hinner_closed : ∀ s ∈ Set.Icc (1 / b₁) (1 / a₁),
      (∫ t in (1 / b₂)..(1 / a₂), (s + t)⁻¹) =
        Real.log (s + 1 / a₂) - Real.log (s + 1 / b₂) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1
    have hle2 : 1 / b₂ ≤ 1 / a₂ := (one_div_le_one_div hb₂ ha₂).mpr hab₂.le
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (s + t)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hle2] at ht
      have hpos : 0 < s + t := add_pos hs_pos (lt_of_lt_of_le (one_div_pos.mpr hb₂) ht.1)
      have hd : HasDerivAt (fun t : ℝ => s + t) 1 t := (hasDerivAt_id t).const_add s
      simpa using hd.log hpos.ne'
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle2]
      refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht => ?_
      exact (add_pos hs_pos (lt_of_lt_of_le (one_div_pos.mpr hb₂) ht.1)).ne'
  have houter_cont : ContinuousOn (fun s : ℝ => ∫ t in (1 / b₂)..(1 / a₂), (s + t)⁻¹)
      (Set.Icc (1 / b₁) (1 / a₁)) := by
    refine ContinuousOn.congr ?_ hinner_closed
    refine ContinuousOn.sub
      (ContinuousOn.log (continuousOn_id.add continuousOn_const) fun s hs =>
        (add_pos (lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1) (one_div_pos.mpr ha₂)).ne')
      (ContinuousOn.log (continuousOn_id.add continuousOn_const) fun s hs =>
        (add_pos (lt_of_lt_of_le (one_div_pos.mpr hb₁) hs.1) (one_div_pos.mpr hb₂)).ne')
  rw [intervalIntegral_recip_sub ha₁ hab₁ houter_cont]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le hab₁.le] at hz
  have hz_pos : 0 < z := lt_of_lt_of_le ha₁ hz.1
  have h1z_mem : 1 / z ∈ Set.Icc (1 / b₁) (1 / a₁) :=
    ⟨(one_div_le_one_div hb₁ hz_pos).mpr hz.2, (one_div_le_one_div hz_pos ha₁).mpr hz.1⟩
  rw [hinner (1 / z) h1z_mem, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun z' hz' => ?_
  rw [Set.uIcc_of_le hab₂.le] at hz'
  have hz'_pos : 0 < z' := lt_of_lt_of_le ha₂ hz'.1
  field_simp [hz_pos.ne', hz'_pos.ne', (add_pos hz_pos hz'_pos).ne']
  ring

/-- Exact reflected archimedean identity for any `q : Partition17`:
`D_P_plus q.core q.orders = D_P_max`. -/
theorem D_P_plus_eq_D_P_max (q : Partition17) :
    D_P_plus q.core (fun i => (q.orders i : ℝ)) = D_P_max := by
  have hstep_q : stepFn q.core.ℓ q.core.r (fun i => (q.orders i : ℝ)) = aProfile := q.mark_eq
  let ℓ₂ : Fin 2 → ℝ := ![2 / 5, 4 / 5]
  let r₂ : Fin 2 → ℝ := ![9 / 5, 3 / 2]
  let a₂ : Fin 2 → ℝ := ![1, 1]
  have hpos₂ : ∀ i : Fin 2, 0 < ℓ₂ i := fun i => by fin_cases i <;> norm_num [ℓ₂]
  have hlt₂ : ∀ i : Fin 2, ℓ₂ i < r₂ i := fun i => by fin_cases i <;> norm_num [ℓ₂, r₂]
  have hstep₂ : stepFn ℓ₂ r₂ a₂ = aProfile := by
    ext u; simp [stepFn, Fin.sum_univ_two, ℓ₂, r₂, a₂, aProfile]
  rw [D_P_plus_eq_half_archSumInner, hstep_q, ← hstep₂,
    archSumInner_stepFn_re ℓ₂ r₂ hpos₂ hlt₂ a₂]
  unfold D_P_max
  congr 1
  -- Rewrite each of the 4 integrals over `[2/5, 9/5] × [2/5, 9/5]` using `setIntegral_indicator`
  have hdouble : ∀ i j : Fin 2,
      conjKernel (recipBand (ℓ₂ i) (r₂ i) (hpos₂ i) (hlt₂ i))
                 (recipBand (ℓ₂ j) (r₂ j) (hpos₂ j) (hlt₂ j)) =
      ∫ z in (2 / 5 : ℝ)..(9 / 5), ∫ z' in (2 / 5 : ℝ)..(9 / 5),
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') := by
    intro i j
    rw [conjKernel_recipBand_eq_doubleIntegral (hpos₂ i) (hlt₂ i) (hpos₂ j) (hlt₂ j)]
    have hsub_i : (2 / 5 : ℝ) ≤ ℓ₂ i ∧ r₂ i ≤ 9 / 5 := by fin_cases i <;> norm_num [ℓ₂, r₂]
    have hsub_j : (2 / 5 : ℝ) ≤ ℓ₂ j ∧ r₂ j ≤ 9 / 5 := by fin_cases j <;> norm_num [ℓ₂, r₂]
    have hIoc_eq : ∀ {c d : ℝ} (hc : (2 / 5 : ℝ) ≤ c) (hcd : c < d) (hd : d ≤ 9 / 5)
        (g : ℝ → ℝ),
        (∫ x in c..d, g x) =
          ∫ x in (2 / 5 : ℝ)..(9 / 5), Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) x * g x := by
      intro c d hc hcd hd g
      rw [intervalIntegral.integral_of_le hcd.le,
        intervalIntegral.integral_of_le (by norm_num : (2 / 5 : ℝ) ≤ 9 / 5)]
      have heq : (fun x => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) x * g x) =
          Set.indicator (Set.Ico c d) g := by
        ext x; by_cases h : x ∈ Set.Ico c d <;> simp [h]
      rw [heq, setIntegral_indicator measurableSet_Ico]
      have hinter : Set.Ioc (2 / 5 : ℝ) (9 / 5) ∩ Set.Ico c d =
          (if c = 2 / 5 then Set.Ioo c d else Set.Ico c d) := by
        ext x
        split_ifs with hEq
        · subst hEq; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo]
          constructor
          · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hd⟩, ⟨h1.le, h2⟩⟩
        · simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
          have hc_gt : 2 / 5 < c := lt_of_le_of_ne hc (Ne.symm hEq)
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro ⟨h1, h2⟩; exact ⟨⟨hc_gt.trans_le h1, h2.le.trans hd⟩, ⟨h1, h2⟩⟩
      rw [hinter]
      split_ifs
      · rw [integral_Ioc_eq_integral_Ioo]
      · rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
    rw [hIoc_eq hsub_i.1 (hlt₂ i) hsub_i.2]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [hIoc_eq hsub_j.1 (hlt₂ j) hsub_j.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z' _ => by ring
  -- Now sum the 4 terms using `integral_add`
  have hcont_ker : ContinuousOn (fun p : ℝ × ℝ => 1 / ((p.1 + p.2) * p.1 * p.2))
      (Set.Icc (2 / 5) (9 / 5) ×ˢ Set.Icc (2 / 5) (9 / 5)) := by
    refine continuousOn_const.div
      (((continuousOn_fst.add continuousOn_snd).mul continuousOn_fst).mul continuousOn_snd) ?_
    intro p hp
    have h1 : 0 < p.1 := by linarith [hp.1.1]
    have h2 : 0 < p.2 := by linarith [hp.2.1]
    positivity
  have hint_inner : ∀ (i j : Fin 2) (z : ℝ), z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5) →
      IntervalIntegrable (fun z' =>
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z'))
        volume (2 / 5) (9 / 5) := by
    intro i j z hz
    have hf : IntervalIntegrable (fun z' => 1 / ((z + z') * z * z')) volume (2 / 5) (9 / 5) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (2 / 5 : ℝ) ≤ 9 / 5)]
      exact hcont_ker.comp (continuousOn_const.prodMk continuousOn_id)
        (fun z' hz' => ⟨hz, hz'⟩)
    have heq : (fun z' =>
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun z' =>
          Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z * (1 / ((z + z') * z * z'))) := by
      ext z'; by_cases h : z' ∈ Set.Ico (ℓ₂ j) (r₂ j) <;> simp [h, div_eq_mul_inv, mul_assoc]
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hf.const_mul _)).indicator measurableSet_Ico
  have hint_outer : ∀ (i j : Fin 2),
      IntervalIntegrable (fun z => ∫ z' in (2 / 5 : ℝ)..(9 / 5),
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z'))
        volume (2 / 5) (9 / 5) := by
    intro i j
    have hcont_g : ContinuousOn (fun z => ∫ z' in (ℓ₂ j)..(r₂ j), 1 / ((z + z') * z * z'))
        (Set.Icc (2 / 5) (9 / 5)) := by
      have hclosed : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
          (∫ z' in (ℓ₂ j)..(r₂ j), 1 / ((z + z') * z * z')) =
            (1 / z ^ 2) * ((Real.log (r₂ j) - Real.log (z + r₂ j)) -
              (Real.log (ℓ₂ j) - Real.log (z + ℓ₂ j))) := by
        intro z hz
        have hz_pos : 0 < z := by linarith [hz.1]
        have hrew : (∫ z' in (ℓ₂ j)..(r₂ j), 1 / ((z + z') * z * z')) =
            (1 / z ^ 2) * ∫ z' in (ℓ₂ j)..(r₂ j), (z'⁻¹ - (z + z')⁻¹) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun z' hz' => ?_
          rw [Set.uIcc_of_le (hlt₂ j).le] at hz'
          have hz'_pos : 0 < z' := lt_of_lt_of_le (hpos₂ j) hz'.1
          field_simp [hz_pos.ne', hz'_pos.ne', (add_pos hz_pos hz'_pos).ne']
          ring
        rw [hrew]
        congr 1
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun z' => Real.log z' - Real.log (z + z')) ?_ ?_
        · intro z' hz'
          rw [Set.uIcc_of_le (hlt₂ j).le] at hz'
          have hz'_pos : 0 < z' := lt_of_lt_of_le (hpos₂ j) hz'.1
          have h1 : HasDerivAt Real.log z'⁻¹ z' := Real.hasDerivAt_log hz'_pos.ne'
          have h2 : HasDerivAt (fun x => Real.log (z + x)) (z + z')⁻¹ z' := by
            simpa using ((hasDerivAt_id z').const_add z).log (add_pos hz_pos hz'_pos).ne'
          exact h1.sub h2
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (hlt₂ j).le]
          refine ContinuousOn.sub
            (ContinuousOn.inv₀ continuousOn_id fun z' hz' => (lt_of_lt_of_le (hpos₂ j) hz'.1).ne')
            (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun z' hz' =>
              (add_pos hz_pos (lt_of_lt_of_le (hpos₂ j) hz'.1)).ne')
      refine ContinuousOn.congr ?_ hclosed
      refine ContinuousOn.mul
        (continuousOn_const.div (continuousOn_pow 2) fun z hz => pow_ne_zero 2 (by linarith [hz.1]))
        (ContinuousOn.sub
          (continuousOn_const.sub (ContinuousOn.log (continuousOn_id.add continuousOn_const)
            fun z hz => (add_pos (by linarith [hz.1]) ((hpos₂ j).trans (hlt₂ j))).ne'))
          (continuousOn_const.sub (ContinuousOn.log (continuousOn_id.add continuousOn_const)
            fun z hz => (add_pos (by linarith [hz.1]) (hpos₂ j)).ne')))
    have hIoc_j : ∀ z : ℝ, (∫ z' in (2 / 5 : ℝ)..(9 / 5),
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z')) =
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i))
          (fun z => ∫ z' in (ℓ₂ j)..(r₂ j), 1 / ((z + z') * z * z')) z := by
      intro z
      have hsub_j : (2 / 5 : ℝ) ≤ ℓ₂ j ∧ r₂ j ≤ 9 / 5 := by fin_cases j <;> norm_num [ℓ₂, r₂]
      by_cases hz : z ∈ Set.Ico (ℓ₂ i) (r₂ i)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        simp only [one_mul]
        rw [intervalIntegral.integral_of_le (by norm_num : (2 / 5 : ℝ) ≤ 9 / 5),
          intervalIntegral.integral_of_le (hlt₂ j).le]
        have heq : (fun z' => Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' /
            ((z + z') * z * z')) =
            Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun z' => 1 / ((z + z') * z * z')) := by
          ext z'; by_cases h : z' ∈ Set.Ico (ℓ₂ j) (r₂ j) <;> simp [h]
        rw [heq, setIntegral_indicator measurableSet_Ico]
        have hinter : Set.Ioc (2 / 5 : ℝ) (9 / 5) ∩ Set.Ico (ℓ₂ j) (r₂ j) =
            (if ℓ₂ j = 2 / 5 then Set.Ioo (ℓ₂ j) (r₂ j) else Set.Ico (ℓ₂ j) (r₂ j)) := by
          ext x; split_ifs with hEq
          · rw [hEq]; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo]
            constructor
            · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hsub_j.2⟩, ⟨h1.le, h2⟩⟩
          · simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
            have hgt : 2 / 5 < ℓ₂ j := lt_of_le_of_ne hsub_j.1 (Ne.symm hEq)
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro ⟨h1, h2⟩; exact ⟨⟨hgt.trans_le h1, h2.le.trans hsub_j.2⟩, ⟨h1, h2⟩⟩
        rw [hinter]
        split_ifs
        · rw [integral_Ioc_eq_integral_Ioo]
        · rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        simp
    simp_rw [hIoc_j]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hcont_g.mono (by rw [Set.uIcc_of_le (by norm_num)]) |>.intervalIntegrable)).indicator
      measurableSet_Ico
  have hsum_step : (∑ i : Fin 2, ∑ j : Fin 2, a₂ i * a₂ j *
      conjKernel (recipBand (ℓ₂ i) (r₂ i) (hpos₂ i) (hlt₂ i))
                 (recipBand (ℓ₂ j) (r₂ j) (hpos₂ j) (hlt₂ j))) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ z in (2 / 5 : ℝ)..(9 / 5), ∫ z' in (2 / 5 : ℝ)..(9 / 5),
        Set.indicator (Set.Ico (ℓ₂ i) (r₂ i)) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico (ℓ₂ j) (r₂ j)) (fun _ => (1 : ℝ)) z' / ((z + z') * z * z') := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ha_one : a₂ i * a₂ j = 1 := by fin_cases i <;> fin_cases j <;> norm_num [a₂]
    rw [ha_one, one_mul, hdouble i j]
  rw [hsum_step]
  simp only [Fin.sum_univ_two]
  rw [← intervalIntegral.integral_add (hint_outer 0 0) (hint_outer 0 1),
    ← intervalIntegral.integral_add (hint_outer 1 0) (hint_outer 1 1),
    ← intervalIntegral.integral_add ((hint_outer 0 0).add (hint_outer 0 1))
      ((hint_outer 1 0).add (hint_outer 1 1))]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le (by norm_num : (2 / 5 : ℝ) ≤ 9 / 5)] at hz
  rw [← intervalIntegral.integral_add (hint_inner 0 0 z hz) (hint_inner 0 1 z hz),
    ← intervalIntegral.integral_add (hint_inner 1 0 z hz) (hint_inner 1 1 z hz),
    ← intervalIntegral.integral_add ((hint_inner 0 0 z hz).add (hint_inner 0 1 z hz))
      ((hint_inner 1 0 z hz).add (hint_inner 1 1 z hz))]
  refine intervalIntegral.integral_congr fun z' _ => ?_
  simp only [ℓ₂, r₂, Matrix.cons_val_zero, Matrix.cons_val_one, aProfile]
  ring

theorem archCost_le_C_P_diag_add_D_P_max (q : Partition17) :
    q.archCost ≤ C_P_diag + D_P_max := by
  unfold Partition17.archCost
  linarith [C_P_form_le_C_P_diag q, D_P_plus_eq_D_P_max q]

/-- Explicit real expansion of `W_Q f` for any compactly supported real step profile `f`. -/
theorem W_Q_eq_explicit_of_isStepProfile {f : ℝ → ℝ}
    (hf : IsStepProfile (fun u => (f u : ℂ))) :
    W_Q f =
      A_real f + (B_int (fun u => (f u : ℂ))).re * (R_int (fun u => (f u : ℂ))).re -
        ∑' p : ℕ, if p.Prime then C_p0 p f else 0 := by
  let fC : ℝ → ℂ := fun u => (f u : ℂ)
  have hB_im : (B_int fC).im = 0 := by
    unfold B_int fC
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ)) = fun u : ℝ => ((f u / u : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_im]
  have hR_im : (R_int fC).im = 0 := by
    unfold R_int fC
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ) ^ 2) = fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_im]
  obtain ⟨a, b, _, ha, hab, _, hsupp, _⟩ := hf.exists_support_bounds
  have hK_zero : ∀ {y : ℝ}, b / a ≤ y → K_corr fC fC y = 0 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (ha.trans hab) ha) hy
    unfold K_corr
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    by_cases hu_mem : u ∈ Set.Ico a b
    · have huy : u / y ∉ Set.Ico a b := fun h => by
        have h1 : a * y ≤ u := (le_div_iff₀ hy_pos).mp h.1
        have h2 : b ≤ y * a := (div_le_iff₀ ha).mp hy
        linarith [hu_mem.2]
      simp only [fC]
      rw [hsupp (u / y) huy, zero_mul, zero_div]
    · simp only [fC]
      rw [hsupp u hu_mem, star_zero, mul_zero, zero_div]
  have hCp0_zero : ∀ p : ℕ, b / a ≤ (p : ℝ) → C_p0_inner p fC fC = 0 := by
    intro p hp
    unfold C_p0_inner
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 < b / a := (one_lt_div ha).mpr hab
      linarith
    have htsum : (∑' j : ℕ, (1 / 2 : ℂ) *
        (K_corr fC fC ((p : ℝ) ^ (j + 1)) + star (K_corr fC fC ((p : ℝ) ^ (j + 1))))) = 0 := by
      have hzero : ∀ j : ℕ, (1 / 2 : ℂ) *
          (K_corr fC fC ((p : ℝ) ^ (j + 1)) + star (K_corr fC fC ((p : ℝ) ^ (j + 1)))) = 0 := by
        intro j
        have hpow : b / a ≤ (p : ℝ) ^ (j + 1) := by
          calc b / a ≤ (p : ℝ) := hp
            _ = (p : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℝ) ^ (j + 1) := pow_le_pow_right₀ hp1 (Nat.succ_pos j)
        rw [hK_zero hpow, star_zero, add_zero, mul_zero]
      simp_rw [hzero, tsum_zero]
    rw [htsum, mul_zero]
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (b / a)
  have hsummable : Summable (fun p : ℕ => if p.Prime then C_p0_inner p fC fC else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range P₀) fun p hp => ?_
    have hge : P₀ ≤ p := not_lt.mp (Finset.mem_range.not.mp hp)
    have hba : b / a ≤ (p : ℝ) := hP₀.le.trans (Nat.cast_le.mpr hge)
    split_ifs
    · exact hCp0_zero p hba
    · rfl
  unfold W_Q W_Q_inner A_real C_p0
  change (A_real_inner fC fC +
    (1 / 2 : ℂ) * (B_int fC * star (R_int fC) + R_int fC * star (B_int fC)) -
    ∑' p : ℕ, if p.Prime then C_p0_inner p fC fC else 0).re = _
  rw [Complex.sub_re, Complex.add_re]
  have hBR : ((1 / 2 : ℂ) * (B_int fC * star (R_int fC) + R_int fC * star (B_int fC))).re =
      (B_int fC).re * (R_int fC).re := by
    simp [Complex.mul_re, Complex.add_re, hB_im, hR_im]
    ring
  have htsum_re : (∑' p : ℕ, if p.Prime then C_p0_inner p fC fC else 0).re =
      ∑' p : ℕ, if p.Prime then (C_p0_inner p fC fC).re else 0 := by
    rw [Complex.re_tsum hsummable]
    refine tsum_congr fun p => ?_
    split_ifs <;> simp
  rw [hBR, htsum_re]

lemma C_p0_scale (p : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    C_p0 p (fun u => c * f u) = c ^ 2 * C_p0 p f := by
  unfold C_p0 C_p0_inner
  have hK : ∀ y : ℝ, K_corr (fun u => ((c * f u : ℝ) : ℂ)) (fun u => ((c * f u : ℝ) : ℂ)) y =
      ((c ^ 2 : ℝ) : ℂ) * K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) y := fun y => by
    unfold K_corr
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal, sq]
    ring
  simp_rw [hK]
  have hterm : ∀ j : ℕ,
      (1 / 2 : ℂ) * (((c ^ 2 : ℝ) : ℂ) * K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1)) +
        star (((c ^ 2 : ℝ) : ℂ) * K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1)))) =
      ((c ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) *
        (K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1)) +
          star (K_corr (fun u => (f u : ℂ)) (fun u => (f u : ℂ)) ((p : ℝ) ^ (j + 1))))) := fun j => by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [← mul_assoc, mul_comm ((Real.log p : ℝ) : ℂ), mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact match between `NullProfiles.C_p0 p.val aProfile` and `FieldSetup.Cp0_a p 2`. -/
theorem C_p0_aProfile_eq_Cp0_a (p : Nat.Primes) :
    C_p0 p.val aProfile = Cp0_a p 2 := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have hp_pos : (0 : ℝ) < p.val := by linarith
  have hlo : (p.val : ℝ) ^ (-(2 : ℤ)) < 2 / 5 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    have h4 : (4 : ℝ) ≤ (p.val : ℝ) ^ 2 := by nlinarith
    have hinv : ((p.val : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h4
    linarith
  have hhi : 9 / 5 < (p.val : ℝ) ^ ((2 : ℤ) + 1) := by
    have h8 : (8 : ℝ) ≤ (p.val : ℝ) ^ 3 := by nlinarith [sq_nonneg ((p.val : ℝ) - 2)]
    rw [show ((2 : ℤ) + 1) = (3 : ℕ) from rfl, zpow_natCast]
    linarith
  have hK_eq : ∀ k : ℕ, 1 ≤ k →
      K_corr (fun u => (aProfile u : ℂ)) (fun u => (aProfile u : ℂ)) ((p.val : ℝ) ^ k) =
        ((∫ z in ((p.val : ℝ) ^ (-(2 : ℤ)))..((p.val : ℝ) ^ ((2 : ℤ) + 1)),
            aProfile z * aProfile (z / (p.val : ℝ) ^ k) / z ^ 2 : ℝ) : ℂ) := by
    intro k _
    unfold K_corr
    have hreal : (fun u : ℝ => (aProfile (u / (p.val : ℝ) ^ k) : ℂ) *
        star (aProfile u : ℂ) / (u : ℂ) ^ 2) =
        fun u : ℝ => ((aProfile u * aProfile (u / (p.val : ℝ) ^ k) / u ^ 2 : ℝ) : ℂ) := by
      ext u
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow]
      ring
    rw [hreal, integral_complex_ofReal]
    congr 1
    rw [intervalIntegral.integral_of_le (hlo.le.trans (by linarith))]
    calc ∫ u in Set.Ioi (0 : ℝ), aProfile u * aProfile (u / (p.val : ℝ) ^ k) / u ^ 2
        = ∫ u : ℝ, aProfile u * aProfile (u / (p.val : ℝ) ^ k) / u ^ 2 := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
          have hnot : u ∉ Set.Ico (2 / 5 : ℝ) (9 / 5) := fun hmem =>
            hu (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 5) hmem.1)
          rw [aProfile_eq_zero_of_not_mem_I hnot, zero_mul, zero_div]
      _ = ∫ u in Set.Ioc ((p.val : ℝ) ^ (-(2 : ℤ))) ((p.val : ℝ) ^ ((2 : ℤ) + 1)),
            aProfile u * aProfile (u / (p.val : ℝ) ^ k) / u ^ 2 := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
          have hnot : u ∉ Set.Ico (2 / 5 : ℝ) (9 / 5) := fun hmem =>
            hu ⟨hlo.trans_le hmem.1, hmem.2.le.trans hhi.le⟩
          rw [aProfile_eq_zero_of_not_mem_I hnot, zero_mul, zero_div]
  have hK_zero : ∀ j : ℕ, 4 ≤ j →
      K_corr (fun u => (aProfile u : ℂ)) (fun u => (aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)) = 0 := by
    intro j hj
    rw [hK_eq (j + 1) (Nat.succ_pos j)]
    have hpow : (9 / 2 : ℝ) ≤ (p.val : ℝ) ^ (j + 1) := by
      have h5 : (2 : ℝ) ^ 5 ≤ (p.val : ℝ) ^ (j + 1) :=
        (pow_le_pow_left₀ (by norm_num) hp2 5).trans (pow_le_pow_right₀ (by linarith) (by omega))
      norm_num at h5; linarith
    have hint0 : (∫ z in ((p.val : ℝ) ^ (-(2 : ℤ)))..((p.val : ℝ) ^ ((2 : ℤ) + 1)),
        aProfile z * aProfile (z / (p.val : ℝ) ^ (j + 1)) / z ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun z _ => by
        rw [aProfile_mul_shift_eq_zero hpow z, zero_div], intervalIntegral.integral_zero]
    rw [hint0, Complex.ofReal_zero]
  unfold C_p0 C_p0_inner Cp0_a
  rw [tsum_eq_sum (s := Finset.range 4) (fun j hj => by
    have hj4 : 4 ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    rw [hK_zero j hj4, star_zero, add_zero, mul_zero])]
  have hsum_eq : (∑ j ∈ Finset.range 4, (1 / 2 : ℂ) *
      (K_corr (fun u => (aProfile u : ℂ)) (fun u => (aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1)) +
        star (K_corr (fun u => (aProfile u : ℂ)) (fun u => (aProfile u : ℂ)) ((p.val : ℝ) ^ (j + 1))))) =
      ((∑ k ∈ Finset.Icc 1 (2 * 2),
          ∫ z in ((p.val : ℝ) ^ (-(2 : ℤ)))..((p.val : ℝ) ^ ((2 : ℤ) + 1)),
            aProfile z * aProfile (z / (p.val : ℝ) ^ k) / z ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [hK_eq (j + 1) (Nat.succ_pos j), Complex.star_def, Complex.conj_ofReal]
      ring
  rw [hsum_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

lemma C_p0_aProfile_eq_zero_of_ge_five {p : Nat.Primes} (hp : 5 ≤ p.val) :
    C_p0 p.val aProfile = 0 := by
  rw [C_p0_aProfile_eq_Cp0_a p]
  exact Cp0_a_eq_zero_of_ge_five hp 2

/-- Conservation of integrated linear order `R_slot` across packet, symmetric, and scalar blocks
(discharging `FiniteFrame.totalMass`). -/
lemma sum_R_slot_symTargetProfile (F : CyclotomicFieldData) {N : ℕ} (P : CorePartition N)
    (t a : Fin N → ℕ) (m : ℕ) :
    ∑ k : Fin (2 * m + 1), R_slot F (symTargetProfile F P t a m k) =
      (Fintype.card F.G : ℝ) * (symRank (2 * m) : ℝ) *
        ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) := by
  have hsum_k : ∀ (g : F.G) (u : ℝ),
      ∑ k : Fin (2 * m + 1), symTargetProfile F P t a m k g u =
        (symRank (2 * m) : ℝ) * (2 * m : ℝ) * SymPresentationResult.traceStep P t u := by
    intro g u
    unfold symTargetProfile slotProfileOfPieces SymPresentationResult.traceStep
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Set.Ico (P.ℓ i) (P.r i)
    · simp only [Set.indicator_of_mem hu]
      have hzero : ∑ k : Fin (2 * m + 1), ((k.val : ℝ) - (m : ℝ)) = 0 := by
        have htri : ∑ k : Fin (2 * m + 1), (k.val : ℝ) = (2 * m + 1 : ℝ) * (m : ℝ) := by
          have hnat : 2 * ∑ k ∈ Finset.range (2 * m + 1), k = (2 * m) * (2 * m + 1) := by
            have h1 := Finset.sum_range_id_mul_two (2 * m + 1)
            have h2 : 2 * m + 1 - 1 = 2 * m := by omega
            rw [h2] at h1
            linarith
          have hreal : (2 : ℝ) * ∑ k : Fin (2 * m + 1), (k.val : ℝ) = (2 * m : ℝ) * (2 * m + 1 : ℝ) := by
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ)) (2 * m + 1)]
            have hc := congrArg (Nat.cast (R := ℝ)) hnat
            push_cast at hc
            exact hc
          linarith
        rw [Finset.sum_sub_distrib, htri, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hzero, zero_mul, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, symRank]
      push_cast; ring
    · simp [Set.indicator_of_notMem hu]
  have hR_step : ∀ {f : ℝ → ℝ}, IsRealStepProfile f →
      IntegrableOn (fun u : ℝ => f u / u ^ 2) (Set.Ioi 0) volume := by
    intro f hf
    have h1 := hf.toComplex.integrableOn_mellin 1
    have heq : (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) =
        fun u : ℝ => (f u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - 1) := by
      ext u
      rw [show (-(1 : ℂ) - 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
        Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, sq]
    have h2 : IntegrableOn (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) (Set.Ioi 0) volume := by
      rwa [heq]
    exact h2.re
  have hR_real : ∀ (f : ℝ → ℝ),
      (R_int (fun u => (f u : ℂ))).re = ∫ u in Set.Ioi (0 : ℝ), f u / u ^ 2 := fun f => by
    unfold R_int
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ) ^ 2) = fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  unfold R_slot
  rw [Finset.sum_comm]
  have hinner : ∀ g : F.G,
      ∑ k : Fin (2 * m + 1), (R_int (fun u => (symTargetProfile F P t a m k g u : ℂ))).re =
        (symRank (2 * m) : ℝ) * ((2 * m : ℝ) *
          (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) := by
    intro g
    simp_rw [hR_real]
    rw [← integral_finsetSum _ fun k _ => hR_step ((isRealSlotStepProfile_symTargetProfile F P t a m k) g)]
    have hrew : (fun u : ℝ => ∑ k : Fin (2 * m + 1), symTargetProfile F P t a m k g u / u ^ 2) =
        fun u : ℝ => ((symRank (2 * m) : ℝ) * (2 * m : ℝ)) *
          (SymPresentationResult.traceStep P t u / u ^ 2) := by
      ext u
      rw [← Finset.sum_div, hsum_k g u]
      ring
    rw [hrew, integral_const_mul]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_R_slot_pkt_eq {F : CyclotomicFieldData} {N m J₀ K : ℕ} {P : CorePartition N}
    {t a b : Fin N → ℕ} {Cls : Type} [DecidableEq Cls] {cls : F.G × Fin N → Cls}
    (pres : SymPresentationResult F P t a b cls m J₀ K) :
    ∑ j : pres.ιP, R_slot F (pres.q_pkt j) =
      (Fintype.card F.G : ℝ) * (symRank (2 * m) : ℝ) *
        ((2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep P t u : ℂ))).re) +
      ∑ h : pres.ιH, R_slot F (pres.q_sc h) := by
  have hR_step : ∀ {f : ℝ → ℝ}, IsRealStepProfile f →
      IntegrableOn (fun u : ℝ => f u / u ^ 2) (Set.Ioi 0) volume := by
    intro f hf
    have h1 := hf.toComplex.integrableOn_mellin 1
    have heq : (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) =
        fun u : ℝ => (f u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - 1) := by
      ext u
      rw [show (-(1 : ℂ) - 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
        Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, sq]
    exact (heq ▸ h1).re
  have hR_real : ∀ (f : ℝ → ℝ),
      (R_int (fun u => (f u : ℂ))).re = ∫ u in Set.Ioi (0 : ℝ), f u / u ^ 2 := fun f => by
    unfold R_int
    have heq : (fun u : ℝ => (f u : ℂ) / (u : ℂ) ^ 2) = fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  rw [← sum_R_slot_symTargetProfile F P t a m]
  unfold R_slot
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (2 * m + 1))),
    Finset.sum_comm (s := Finset.univ (α := pres.ιH)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [hR_real]
  rw [← integral_finsetSum _ fun j _ => hR_step (pres.hpkt_step j g),
    ← integral_finsetSum _ fun k _ => hR_step (isRealSlotStepProfile_symTargetProfile F P t a m k g),
    ← integral_finsetSum _ fun h _ => hR_step (pres.hq_sc_step h g),
    ← integral_add
      (integrable_finsetSum _ fun k _ => hR_step (isRealSlotStepProfile_symTargetProfile F P t a m k g))
      (integrable_finsetSum _ fun h _ => hR_step (pres.hq_sc_step h g))]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [← Finset.sum_div, ← add_div, pres.hsum_ord g u]

end ArchimedeanComparisons

/-! ## Section 4 · Concrete Metric Frame, Transfer Inputs, and Reduction to `CalibratedGraphs` -/

section ConcreteFrame17

open MeasureTheory _root_.TwoBand.Height.MetricFlag

/-- `EM k M` is totally complex since it contains `i0 k` with `(i0 k)^2 = -1`. -/
instance instIsTotallyComplexEM (k M : ℕ) : NumberField.IsTotallyComplex (EM k M) where
  isComplex v := by
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
    intro hreal
    have hreal_emb : NumberField.ComplexEmbedding.IsReal v.embedding :=
      NumberField.InfinitePlace.isReal_iff.mp hreal
    have hi : v.embedding (embE0ToEM k M (i0 k)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, i0_sq, map_neg, map_one, map_neg, map_one]
    have hconj : starRingEnd ℂ (v.embedding (embE0ToEM k M (i0 k))) =
        v.embedding (embE0ToEM k M (i0 k)) := by
      have h := congrFun (congrArg DFunLike.coe hreal_emb) (embE0ToEM k M (i0 k))
      simpa using h
    have him : (v.embedding (embE0ToEM k M (i0 k))).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hsq : ((v.embedding (embE0ToEM k M (i0 k))).re) ^ 2 = -1 := by
      have hre := congrArg Complex.re hi
      simp [sq, Complex.mul_re, him] at hre
      linarith
    nlinarith [sq_nonneg (v.embedding (embE0ToEM k M (i0 k))).re]

/-- Complete any nonzero vector `x : Fin 2 → E` over a field `E` to a unimodular matrix
`P ∈ SL₂(E)` whose first row is `x`. -/
def completeToSL2 {E : Type*} [Field E] (x : Fin 2 → E) (hx : x ≠ 0) :
    { P : Matrix (Fin 2) (Fin 2) E // P.det = 1 ∧ ∀ j : Fin 2, P 0 j = x j } :=
  if h0 : x 0 ≠ 0 then
    ⟨!![x 0, x 1; 0, (x 0)⁻¹], by
      rw [Matrix.det_fin_two]
      simp [mul_inv_cancel₀ h0],
      fun j => by fin_cases j <;> simp⟩
  else
    have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      funext j
      fin_cases j
      · exact not_not.mp h0
      · exact h1
    ⟨!![x 0, x 1; -(x 1)⁻¹, 0], by
      rw [Matrix.det_fin_two]
      simp [mul_inv_cancel₀ h1],
      fun j => by fin_cases j <;> simp⟩

/-- The mark `P = (1 - U, ζ - ζ² U)` embedded in `EM k M`. -/
def markPE (k M : ℕ) : Fin 2 → EM k M :=
  fun j => embE0ToEM k M (markP k j)

lemma markPE_ne_zero (k M : ℕ) : markPE k M ≠ 0 := by
  intro h
  apply markP_ne_zero k
  funext j
  have hj := congrFun h j
  simp only [markPE, Pi.zero_apply] at hj
  exact (embE0ToEM k M).injective (by simpa using hj)

/-- Canonical unimodular `SL₂(EM k M)` completion of the mark `markPE k M`. -/
def markMatEM (k M : ℕ) : Matrix (Fin 2) (Fin 2) (EM k M) :=
  (completeToSL2 (markPE k M) (markPE_ne_zero k M)).1

lemma markMatEM_det (k M : ℕ) : (markMatEM k M).det = 1 :=
  (completeToSL2 (markPE k M) (markPE_ne_zero k M)).2.1

lemma markMatEM_row0 (k M : ℕ) (j : Fin 2) : markMatEM k M 0 j = embE0ToEM k M (markP k j) :=
  (completeToSL2 (markPE k M) (markPE_ne_zero k M)).2.2 j

/-- Unimodular `2 × 2` flag matrix over `EM k M` at a finite place `v` of `EM k M`,
pulled back from `placeFlag k (v.comap (embE0ToEM k M))`. -/
def flagMatEM (k M : ℕ) (v : FinPlace (EM k M)) : Matrix (Fin 2) (Fin 2) (EM k M) :=
  let F := placeFlag k (v.comap (embE0ToEM k M))
  !![(F.α 0 : EM k M), (F.α 1 : EM k M); (F.β 0 : EM k M), (F.β 1 : EM k M)]

lemma flagMatEM_det (k M : ℕ) (v : FinPlace (EM k M)) : (flagMatEM k M v).det = 1 := by
  unfold flagMatEM
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast (placeFlag k (v.comap (embE0ToEM k M))).det_eq

lemma flagMatEM_logNorm_eq_hHex (k M : ℕ) (v : FinPlace (EM k M)) :
    (∑ σ : EM k M →+* ℂ, Real.log (Real.sqrt
      (‖((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 0‖ ^ 2 +
       ‖((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 1‖ ^ 2))) /
      (Fintype.card (EM k M →+* ℂ) : ℝ) =
    hHex ((placeFlag k (v.comap (embE0ToEM k M))).alphaK (E0 k)) := by
  set Fl := placeFlag k (v.comap (embE0ToEM k M))
  have hvec : Fl.alphaK (E0 k) = ![(Fl.α 0 : E0 k), (Fl.α 1 : E0 k)] := by
    funext j; fin_cases j <;> rfl
  have hterm : ∀ σ : EM k M →+* ℂ,
      Real.log (Real.sqrt
        (‖((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 0‖ ^ 2 +
         ‖((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 1‖ ^ 2)) =
      (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => (Fl.α j : ℂ))) := fun σ => by
    have hnorm : ‖((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 0‖ ^ 2 +
        ‖((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 1‖ ^ 2 =
        hexNormSq (fun j => (Fl.α j : ℂ)) := by
      unfold hexNormSq rowNormSq
      have heq : ∀ j : Fin 2,
          ((flagMatEM k M v).map σ * hexMat.map Complex.ofReal) 0 j =
          ((fun i => (Fl.α i : ℂ)) ᵥ* hexMat.map Complex.ofReal) j := fun j => by
        simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, flagMatEM, Fl,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, map_intCast]
      rw [heq 0, heq 1]
    rw [hnorm, Real.log_sqrt (hexNormSq_nonneg _)]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (EM k M →+* ℂ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hcard, hvec, hHex_primitive_int Fl.isCoprime_alpha]
  have hhex_int : hexNormSq (fun j => (Fl.α j : ℂ)) =
      (2 / Real.sqrt 3) * ((Fl.α 0 : ℝ) ^ 2 + (Fl.α 0 : ℝ) * (Fl.α 1 : ℝ) + (Fl.α 1 : ℝ) ^ 2) := by
    have h := hexNormSq_int (Fl.α 0) (Fl.α 1)
    convert h using 2
    funext j; fin_cases j <;> rfl
  rw [hhex_int]

/-- Canonical bijection `Gal(K/ℚ) ≃ (K →+* ℂ)` for any Galois subfield `K ⊆ ℂ`. -/
private def galEquivComplexEmbeddings {K : IntermediateField ℚ ℂ} [NumberField K]
    [IsGalois ℚ K] : Gal(K/ℚ) ≃ (K →+* ℂ) :=
  Equiv.ofBijective (fun g => K.val.toRingHom.comp g.toRingHom) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro g₁ g₂ h
      ext x
      have hx := RingHom.congr_fun h x
      simpa using hx
    · rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        NumberField.Embeddings.card K ℂ])

/-- Exact invariance of the archimedean average under `embE0ToEM k M`. -/
lemma archAvg_embE0ToEM (k : ℕ) {M : ℕ} (hM : M.Prime)
    (h_unram : ¬ (M : ℤ) ∣ NumberField.discr (E0 k))
    (f : (Fin 2 → ℂ) → ℝ) (x : Fin 2 → E0 k) :
    (∑ τ : EM k M →+* ℂ, f (fun j => τ (embE0ToEM k M (x j)))) /
      (Fintype.card (EM k M →+* ℂ) : ℝ) =
    (∑ σ : E0 k →+* ℂ, f (fun j => σ (x j))) /
      (Fintype.card (E0 k →+* ℂ) : ℝ) := by
  have : NeZero M := ⟨hM.ne_zero⟩
  have hLHS : ∑ τ : EM k M →+* ℂ, f (fun j => τ (embE0ToEM k M (x j))) =
      ∑ g : Gal(EM k M / ℚ), f (fun j => ((g (embE0ToEM k M (x j)) : EM k M) : ℂ)) :=
    (Fintype.sum_equiv (galEquivComplexEmbeddings (K := EMSubfield k M)) _ _ fun g => rfl).symm
  have hRHS : ∑ σ : E0 k →+* ℂ, f (fun j => σ (x j)) =
      ∑ g₀ : Gal(E0 k / ℚ), f (fun j => ((g₀ (x j) : E0 k) : ℂ)) :=
    (Fintype.sum_equiv (galEquivComplexEmbeddings (K := E0Subfield k)) _ _ fun g => rfl).symm
  rw [hLHS, hRHS]
  have hsplit : ∑ g : Gal(EM k M / ℚ), f (fun j => ((g (embE0ToEM k M (x j)) : EM k M) : ℂ)) =
      (Fintype.card (ZMod M)ˣ : ℝ) * ∑ g₀ : Gal(E0 k / ℚ), f (fun j => ((g₀ (x j) : E0 k) : ℂ)) := by
    rw [Fintype.sum_equiv (galEMEquiv k hM h_unram).toEquiv _
      (fun p : Gal(E0 k / ℚ) × (ZMod M)ˣ => f (fun j => ((p.1 (x j) : E0 k) : ℂ))) fun g => by
      congr 1; funext j
      rw [← galEMEquiv_fst_apply k hM h_unram g (x j), coe_embE0ToEM]; rfl]
    rw [Fintype.sum_prod_type_right]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_EM : (Fintype.card (EM k M →+* ℂ) : ℝ) =
      (Fintype.card (ZMod M)ˣ : ℝ) * (Fintype.card (E0 k →+* ℂ) : ℝ) := by
    have h1 : Fintype.card (EM k M →+* ℂ) = Fintype.card Gal(EM k M / ℚ) :=
      (Fintype.card_congr (galEquivComplexEmbeddings (K := EMSubfield k M))).symm
    have h2 : Fintype.card (E0 k →+* ℂ) = Fintype.card Gal(E0 k / ℚ) :=
      (Fintype.card_congr (galEquivComplexEmbeddings (K := E0Subfield k))).symm
    have h3 : Fintype.card Gal(EM k M / ℚ) = Fintype.card Gal(E0 k / ℚ) * Fintype.card (ZMod M)ˣ := by
      rw [Fintype.card_congr (galEMEquiv k hM h_unram).toEquiv, Fintype.card_prod]
    rw [h1, h2, h3]; push_cast; ring
  have hpos : (Fintype.card (ZMod M)ˣ : ℝ) ≠ 0 := by
    have : Nonempty (ZMod M)ˣ := ⟨1⟩
    positivity
  rw [hsplit, hcard_EM, mul_div_mul_left _ _ hpos]

/-- Fiber weight sum over a finite set of rational primes `S_P`:
for `V_set = S_P.biUnion (pPlaces (EM k M))`, each prime `p ∈ S_P` has fiber weight sum `1`. -/
lemma sum_weight_V_fiber_prime (k M : ℕ) (S_P : Finset Nat.Primes) {p : Nat.Primes} (hp : p ∈ S_P) :
    ∑ v : ↥(S_P.biUnion fun q : Nat.Primes => pPlaces (EM k M) q.val),
      (if v.1.resPrime = p then v.1.place.weight else 0) = 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let V_set := S_P.biUnion fun q : Nat.Primes => pPlaces (EM k M) q.val
  rw [Finset.sum_coe_sort V_set (fun v => if v.resPrime = p then v.place.weight else 0),
    ← Finset.sum_filter]
  have hfilt : V_set.filter (fun v => v.resPrime = p) = pPlaces (EM k M) p.val := by
    ext v
    simp only [Finset.mem_filter, V_set, Finset.mem_biUnion, mem_pPlaces]
    constructor
    · rintro ⟨_, hvp⟩; exact congrArg Subtype.val hvp
    · intro hvp
      exact ⟨⟨p, hp, hvp⟩, Subtype.ext hvp⟩
  rw [hfilt]
  exact sum_weight_pPlaces p.val

/-- Fiber weight sum over `embE0ToEM k M`:
for any base place `w : FinPlace (E0 k)` with `w.resPrime ∈ S_P`, the places of `V_set`
restricting to `w` have weight sum equal to `w.place.weight`. -/
lemma sum_weight_V_fiber_comap (k M : ℕ) (S_P : Finset Nat.Primes) {w : FinPlace (E0 k)}
    (hw : w.resPrime ∈ S_P) :
    ∑ v : ↥(S_P.biUnion fun q : Nat.Primes => pPlaces (EM k M) q.val),
      (if v.1.comap (embE0ToEM k M) = w then v.1.place.weight else 0) = w.place.weight := by
  let V_set := S_P.biUnion fun q : Nat.Primes => pPlaces (EM k M) q.val
  rw [Finset.sum_coe_sort V_set
      (fun v => if v.comap (embE0ToEM k M) = w then v.place.weight else 0),
    ← Finset.sum_filter]
  have hfilt_eq : ∑ v ∈ V_set.filter (fun v => v.comap (embE0ToEM k M) = w), v.place.weight =
      ∑ v : {v : FinPlace (EM k M) // v.comap (embE0ToEM k M) = w}, v.1.place.weight := by
    rw [← Finset.sum_coe_sort (V_set.filter (fun v => v.comap (embE0ToEM k M) = w))]
    refine Fintype.sum_equiv
      { toFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
        invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨w.resPrime, hw, mem_pPlaces.mpr (by
            have hres := congrArg (fun u : FinPlace (E0 k) => u.resPrime.val) v.2
            simpa [FinPlace.resPrime_comap] using hres)⟩, v.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl } _ _ fun _ => rfl
  rw [hfilt_eq]
  have h1 := Place.sum_weight_above (embE0ToEM k M) w.place
  rw [← (FinPlace.aboveEquiv (embE0ToEM k M) w).sum_comp] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rfl

/-- Uniform operator-norm bound `Λ_unif F N J K` is always `≥ 2`. -/
lemma Λ_unif_ge_two (F : CyclotomicFieldData) (N J K : ℕ) :
    (2 : ℝ) ≤ Λ_unif F N J K := by
  unfold Λ_unif
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt
      (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card F.G)]))
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + 6 * K) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) := one_le_pow₀ (by norm_num)
  have hprod : (1 : ℝ) ≤ Real.sqrt (1 + (Fintype.card F.G : ℝ)) *
      (2 : ℝ) ^ (4 + 6 * K) * (4 : ℝ) ^ (2 * J * Fintype.card F.G * N) * (2 : ℝ) ^ (4 + 6 * K) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h2
  linarith

/-- Conservation of squared order mass `R2_slot` across packet, symmetric, and scalar blocks
(discharging `SymTransferInputs.h_multiset_sq`). -/
lemma sum_R2_slot_pkt_eq {F : CyclotomicFieldData} {N m J₀ K : ℕ} {P : CorePartition N}
    {t a b : Fin N → ℕ} {Cls : Type} [DecidableEq Cls] {cls : F.G × Fin N → Cls}
    (pres : SymPresentationResult F P t a b cls m J₀ K) :
    ∑ j : pres.ιP, R2_slot F (pres.q_pkt j) =
      (Fintype.card F.G : ℝ) *
        (∑ k : Fin (2 * m + 1),
          (R_int (fun u => ((symTargetProfile F P t a m k 1 u ^ 2 : ℝ) : ℂ))).re) +
      ∑ h : pres.ιH, R2_slot F (pres.q_sc h) := by
  have hR_step_sq : ∀ {f : ℝ → ℝ}, IsRealStepProfile f →
      IntegrableOn (fun u : ℝ => f u ^ 2 / u ^ 2) (Set.Ioi 0) volume := by
    intro f hf
    obtain ⟨a, b, M_bd, ha, hab, hM_nn, hsupp, hbdd⟩ := hf.toComplex.exists_support_bounds
    have hmeas_f : AEStronglyMeasurable (fun u : ℝ => f u / u ^ 2) (volume.restrict (Set.Ioi 0)) := by
      have h1 := hf.toComplex.integrableOn_mellin 1
      have heq : (fun u : ℝ => ((f u / u ^ 2 : ℝ) : ℂ)) =
          fun u : ℝ => (f u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - 1) := by
        ext u
        rw [show (-(1 : ℂ) - 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
          Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv]
        ring
      exact (heq ▸ h1).re.aestronglyMeasurable
    have hmeas_sq : AEStronglyMeasurable (fun u : ℝ => f u ^ 2 / u ^ 2) (volume.restrict (Set.Ioi 0)) := by
      have hrew : (fun u : ℝ => f u ^ 2 / u ^ 2) =
          fun u : ℝ => (f u / u ^ 2) * (f u / u ^ 2) * u ^ 2 := by
        ext u
        by_cases hu : u = 0
        · subst hu; simp
        · field_simp
      rw [hrew]
      exact (hmeas_f.mul hmeas_f).mul (continuous_pow 2).aestronglyMeasurable
    have hdom_int : IntegrableOn
        (fun u : ℝ => (Set.Ico a b).indicator (fun _ => M_bd ^ 2 / a ^ 2) u) (Set.Ioi 0) volume :=
      (integrableOn_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
          |>.mono_set Set.inter_subset_left)
    refine hdom_int.mono' hmeas_sq (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ico a b
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hf_le : |f u| ≤ M_bd := by simpa [Complex.norm_real] using hbdd u
      have hsq_le : f u ^ 2 ≤ M_bd ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf_le 2
      have ha_le_u : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha.le hu.1 2
      exact div_le_div₀ (sq_nonneg M_bd) hsq_le (sq_pos_of_pos ha) ha_le_u
    · have hf0 : f u = 0 := Complex.ofReal_eq_zero.mp (hsupp u hu)
      simp [Set.indicator_of_notMem hu, hf0]
  have hR_real : ∀ (f : ℝ → ℝ),
      (R_int (fun u => ((f u ^ 2 : ℝ) : ℂ))).re = ∫ u in Set.Ioi (0 : ℝ), f u ^ 2 / u ^ 2 :=
    fun f => by
      unfold R_int
      have heq : (fun u : ℝ => ((f u ^ 2 : ℝ) : ℂ) / (u : ℂ) ^ 2) =
          fun u : ℝ => ((f u ^ 2 / u ^ 2 : ℝ) : ℂ) := by
        ext u; push_cast; rfl
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  have hsym_indep : ∀ (k : Fin (2 * m + 1)) (g : F.G) (u : ℝ),
      symTargetProfile F P t a m k g u = symTargetProfile F P t a m k 1 u := fun k g u => rfl
  have hsym_sum :
      (Fintype.card F.G : ℝ) *
        (∑ k : Fin (2 * m + 1),
          (R_int (fun u => ((symTargetProfile F P t a m k 1 u ^ 2 : ℝ) : ℂ))).re) =
      ∑ g : F.G, ∑ k : Fin (2 * m + 1),
        (R_int (fun u => ((symTargetProfile F P t a m k g u ^ 2 : ℝ) : ℂ))).re := by
    simp_rw [hsym_indep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsym_sum]
  unfold R2_slot
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := pres.ιH)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [hR_real]
  rw [← integral_finsetSum _ fun j _ => hR_step_sq (pres.hpkt_step j g),
    ← integral_finsetSum _ fun k _ => hR_step_sq (isRealSlotStepProfile_symTargetProfile F P t a m k g),
    ← integral_finsetSum _ fun h _ => hR_step_sq (pres.hq_sc_step h g),
    ← integral_add
      (integrable_finsetSum _ fun k _ => hR_step_sq (isRealSlotStepProfile_symTargetProfile F P t a m k g))
      (integrable_finsetSum _ fun h _ => hR_step_sq (pres.hq_sc_step h g))]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [← Finset.sum_div, ← add_div]
  have hsq_id := pres.hsum_test_zero g u (fun x => x ^ 2) (by norm_num)
  rw [hsq_id]

/-- Exact mass of `aProfile` over any `Partition17` equals `markMass`. -/
lemma sum_orders_pieceMass_eq_markMass (q : Partition17) :
    ∑ i : Fin q.N, (q.orders i : ℝ) * pieceMass q.core i = markMass := by
  have h1 : (R_int (fun u => (SymPresentationResult.traceStep q.core q.orders u : ℂ))).re =
      ∑ i : Fin q.N, (q.orders i : ℝ) * pieceMass q.core i :=
    R_int_traceStep_eq q.core q.orders
  rw [← h1, q.mark_eq]
  unfold R_int aProfile markMass
  rw [TwoBand.Height.R_total_val]
  have hsplit : ∀ u : ℝ, (((Set.Ico (2 / 5 : ℝ) (9 / 5)).indicator (fun _ => (1 : ℝ)) u +
      (Set.Ico (4 / 5 : ℝ) (3 / 2)).indicator (fun _ => (1 : ℝ)) u : ℝ) : ℂ) / (u : ℂ) ^ 2 =
      ((((Set.Ico (2 / 5 : ℝ) (9 / 5)).indicator (fun _ => (1 : ℝ)) u / u ^ 2 +
        (Set.Ico (4 / 5 : ℝ) (3 / 2)).indicator (fun _ => (1 : ℝ)) u / u ^ 2) : ℝ) : ℂ) := by
    intro u; push_cast; ring
  simp_rw [hsplit]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  have hint : ∀ (a b : ℝ), 0 < a → a < b →
      IntegrableOn (fun u : ℝ => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) u / u ^ 2)
        (Set.Ioi 0) volume ∧
      (∫ u in Set.Ioi (0 : ℝ), (Set.Ico a b).indicator (fun _ => (1 : ℝ)) u / u ^ 2) =
        a⁻¹ - b⁻¹ := fun a b ha hab => by
    have hsub : Set.Ico a b ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
    have hind : (fun u : ℝ => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) u / u ^ 2) =
        (Set.Ico a b).indicator (fun u : ℝ => u ^ (-2 : ℤ)) := by
      ext u
      by_cases hu : u ∈ Set.Ico a b
      · simp [Set.indicator_of_mem hu, div_eq_mul_inv, zpow_neg]
      · simp [Set.indicator_of_notMem hu]
    rw [hind]
    have hint_Ico : IntegrableOn (fun u : ℝ => u ^ (-2 : ℤ)) (Set.Ico a b) volume := by
      have hcont : ContinuousOn (fun u : ℝ => u ^ (-2 : ℤ)) (Set.Icc a b) :=
        fun u hu => continuousAt_zpow₀ u (-2) (Or.inl (lt_of_lt_of_le ha hu.1).ne') |>.continuousWithinAt
      exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    refine ⟨(integrableOn_indicator_iff measurableSet_Ico).mpr
      (hint_Ico.mono_set (Set.inter_subset_left)), ?_⟩
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hsub,
      MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hpow := integral_zpow (a := a) (b := b) (n := -2)
      (Or.inr ⟨by norm_num, fun h0 => by
        rw [Set.uIcc_of_le hab.le] at h0; linarith [h0.1, ha]⟩)
    rw [show (-2 : ℤ) + 1 = -1 by norm_num] at hpow
    rw [hpow, zpow_neg_one, zpow_neg_one]
    push_cast; ring
  have hI1 := hint (2 / 5) (9 / 5) (by norm_num) (by norm_num)
  have hI2 := hint (4 / 5) (3 / 2) (by norm_num) (by norm_num)
  rw [integral_add hI1.1 hI2.1, hI1.2, hI2.2]
  norm_num

/-- Block index of a coordinate `j : Fin (n + 1) ⊕ ιH` under `eB : Fin (1 + |ιH|) ≃ Option ιH`. -/
def blockOfCoord {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) :
    Fin (n + 1) ⊕ ιH → Fin (1 + Fintype.card ιH) :=
  Sum.elim (fun _ => eB.symm none) (fun h => eB.symm (some h))

/-- Finset of coordinates strictly preceding block `b` in the `eB` ordering. -/
def precCols {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH)) :
    Finset (Fin (n + 1) ⊕ ιH) :=
  Finset.univ.filter (fun j => blockOfCoord eB j < b)

/-- Standard basis row matrix for all coordinates strictly preceding block `b`. -/
def precRowMat {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH)) :
    Matrix (Fin (precCols (n := n) eB b).card) (Fin (n + 1) ⊕ ιH) ℂ :=
  Matrix.of fun i j => if j = ((precCols (n := n) eB b).equivFin.symm i).1 then 1 else 0

private lemma precRowMat_linearIndependent {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH)) :
    LinearIndependent ℂ (precRowMat (n := n) eB b).row := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  set j₀ := ((precCols (n := n) eB b).equivFin.symm i).1
  have h0 := congrFun hg j₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, precRowMat,
    Matrix.of_apply, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single i] at h0
  · simpa [j₀] using h0
  · intro i' _ hi'
    have hne : j₀ ≠ ((precCols (n := n) eB b).equivFin.symm i').1 := fun heq =>
      hi' ((precCols (n := n) eB b).equivFin.symm.injective (Subtype.ext heq.symm))
    simp [hne]
  · intro hnot; exact absurd hi hnot

private lemma symTotalColMetric_inv_apply_ne_block {n : ℕ} {ιH : Type*} [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH)
    {j₁ j₂ : Fin (n + 1) ⊕ ιH} (hne : blockOfCoord eB j₁ ≠ blockOfCoord eB j₂) :
    (symTotalColMetric n ιH L)⁻¹ j₁ j₂ = 0 := by
  rw [symTotalColMetric_inv n ιH hL]
  cases j₁ with
  | inl k₁ =>
    cases j₂ with
    | inl k₂ => exact absurd rfl hne
    | inr h₂ => simp [Matrix.fromBlocks_apply₁₂]
  | inr h₁ =>
    cases j₂ with
    | inl k₂ => simp [Matrix.fromBlocks_apply₂₁]
    | inr h₂ =>
      have hne' : h₁ ≠ h₂ := fun heq => hne (by subst heq; rfl)
      simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne hne']

/-- Prepending a row matrix `A` supported on `blockOfCoord eB j < b` to a `FrameQuotient`
supported on `blockOfCoord eB j = b` yields a valid `FrameQuotient` with identical `logVolume`
in `symTotalColMetric`. -/
def prependBlockRows {κ : Type*} [Fintype κ] {n : ℕ} {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (Q : FrameQuotient κ (Fin (n + 1) ⊕ ιH))
    (hQ_supp : ∀ σ i j, Q.rows σ i j ≠ 0 → blockOfCoord eB j = b) :
    FrameQuotient κ (Fin (n + 1) ⊕ ιH) where
  baseRank := (precCols (n := n) eB b).card + Q.baseRank
  rank := Q.rank
  rows σ := Matrix.of fun i j =>
    Fin.addCases (motive := fun _ => ℂ)
      (fun i₁ => precRowMat (n := n) eB b i₁ j)
      (fun i₂ => Q.rows σ i₂ j)
      (Fin.cast (add_assoc _ _ _) i)
  independent σ := by
    rw [linearIndependent_iff']
    intro s g hg
    let d₁ := (precCols (n := n) eB b).card
    have hsplit : ∀ j,
        (∑ i ∈ s, g i *
          Fin.addCases (motive := fun _ => ℂ)
            (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ i₂ j)
            (Fin.cast (add_assoc d₁ Q.baseRank Q.rank) i)) = 0 := fun j => by
      have hj := congrFun hg j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using hj
    let g₁ : Fin d₁ → ℂ := fun i₁ =>
      let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.castAdd (Q.baseRank + Q.rank) i₁)
      if i ∈ s then g i else 0
    let g₂ : Fin (Q.baseRank + Q.rank) → ℂ := fun i₂ =>
      let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.natAdd d₁ i₂)
      if i ∈ s then g i else 0
    have hsum_eq : ∀ j,
        (∑ i₁ : Fin d₁, g₁ i₁ * precRowMat (n := n) eB b i₁ j) +
        (∑ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ * Q.rows σ i₂ j) = 0 := fun j => by
      rw [← hsplit j]
      have hl : (∑ i₁ : Fin d₁, g₁ i₁ * precRowMat (n := n) eB b i₁ j) +
          (∑ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ * Q.rows σ i₂ j) =
          ∑ k : Fin (d₁ + (Q.baseRank + Q.rank)),
            (let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm k
             if i ∈ s then g i *
               Fin.addCases (motive := fun _ => ℂ)
                 (fun i₁ => precRowMat (n := n) eB b i₁ j)
                 (fun i₂ => Q.rows σ i₂ j) k
             else 0) := by
        rw [Fin.sum_univ_add (a := d₁) (b := Q.baseRank + Q.rank)]
        refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
        · refine Finset.sum_congr rfl fun i₁ _ => ?_
          dsimp only [g₁]; rw [Fin.addCases_left]; split_ifs <;> simp
        · refine Finset.sum_congr rfl fun i₂ _ => ?_
          dsimp only [g₂]; rw [Fin.addCases_right]; split_ifs <;> simp
      rw [hl]
      let eCast : Fin (d₁ + Q.baseRank + Q.rank) ≃ Fin (d₁ + (Q.baseRank + Q.rank)) :=
        finCongr (add_assoc d₁ Q.baseRank Q.rank)
      rw [← Equiv.sum_comp eCast (fun k : Fin (d₁ + (Q.baseRank + Q.rank)) =>
        let i := Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm k
        if i ∈ s then g i *
          Fin.addCases (motive := fun _ => ℂ)
            (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ i₂ j) k
        else 0)]
      have hcast_id : ∀ i : Fin (d₁ + Q.baseRank + Q.rank),
          Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (eCast i) = i := fun _ => Fin.ext rfl
      simp_rw [hcast_id]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun i _ => rfl
    have h1_zero : ∀ i₁ : Fin d₁, g₁ i₁ = 0 := by
      have hlin := linearIndependent_iff'.mp (precRowMat_linearIndependent (n := n) eB b) Finset.univ g₁
      have hcomb : ∑ i₁ ∈ (Finset.univ : Finset (Fin d₁)), g₁ i₁ • (precRowMat (n := n) eB b).row i₁ = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        by_cases hlt : blockOfCoord eB j < b
        · have hq0 : ∑ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ * Q.rows σ i₂ j = 0 :=
            Finset.sum_eq_zero fun i₂ _ => by
              have h0 : Q.rows σ i₂ j = 0 := by
                by_contra hne; exact hlt.ne (hQ_supp σ i₂ j hne)
              rw [h0, mul_zero]
          have hsj := hsum_eq j
          rw [hq0, add_zero] at hsj
          exact hsj
        · refine Finset.sum_eq_zero fun i₁ _ => ?_
          have hne : j ≠ ((precCols (n := n) eB b).equivFin.symm i₁).1 := fun heq => by
            have hmem := ((precCols (n := n) eB b).equivFin.symm i₁).2
            rw [← heq] at hmem
            exact hlt (Finset.mem_filter.mp hmem).2
          simp [precRowMat, hne]
      exact fun i₁ => hlin hcomb i₁ (Finset.mem_univ i₁)
    have h2_zero : ∀ i₂ : Fin (Q.baseRank + Q.rank), g₂ i₂ = 0 := by
      have hlin := linearIndependent_iff'.mp (Q.independent σ) Finset.univ g₂
      have hcomb : ∑ i₂ ∈ (Finset.univ : Finset (Fin (Q.baseRank + Q.rank))), g₂ i₂ • (Q.rows σ).row i₂ = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        have hsj := hsum_eq j
        have h10 : ∑ i₁ : Fin d₁, g₁ i₁ * precRowMat (n := n) eB b i₁ j = 0 :=
          Finset.sum_eq_zero fun i₁ _ => by rw [h1_zero i₁, zero_mul]
        rw [h10, zero_add] at hsj
        exact hsj
      exact fun i₂ => hlin hcomb i₂ (Finset.mem_univ i₂)
    intro i hi
    let k := Fin.cast (add_assoc d₁ Q.baseRank Q.rank) i
    by_cases hk : k.val < d₁
    · let i₁ : Fin d₁ := ⟨k.val, hk⟩
      have hcast : Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.castAdd (Q.baseRank + Q.rank) i₁) = i :=
        Fin.ext rfl
      have h0 := h1_zero i₁
      dsimp only [g₁] at h0
      rw [hcast, ite_eq_left hi] at h0
      exact h0
    · let i₂ : Fin (Q.baseRank + Q.rank) := ⟨k.val - d₁, by have := k.isLt; omega⟩
      have hcast : Fin.cast (add_assoc d₁ Q.baseRank Q.rank).symm (Fin.natAdd d₁ i₂) = i := by
        apply Fin.ext
        have hki : k.val = i.val := rfl
        have hk_ge : d₁ ≤ i.val := by omega
        simp only [Fin.val_cast, Fin.val_natAdd, i₂, hki]
        omega
      have h0 := h2_zero i₂
      dsimp only [g₂] at h0
      rw [hcast, ite_eq_left hi] at h0
      exact h0

private lemma frame17_matrix_inv_decEq_eq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Inv.inv _ (@Matrix.inv ι ℂ _ d1 _) M = @Inv.inv _ (@Matrix.inv ι ℂ _ d2 _) M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma frame17_matrix_det_decEq_eq {I : Type*} [Fintype I] {d1 d2 : DecidableEq I}
    (M : Matrix I I ℂ) :
    @Matrix.det I d1 _ _ _ M = @Matrix.det I d2 _ _ _ M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma frameLogGram_eq_of_det {I ι : Type*} [Fintype I] [Fintype ι]
    [DecidableEq I] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (P : Matrix I ι ℂ) (z : ℂ)
    (h : (P * G⁻¹ * Pᴴ).det = z) :
    frameLogGram G P = Real.log ‖z‖ / 2 := by
  unfold frameLogGram
  have h1 : @Inv.inv _ (@Matrix.inv ι ℂ _ (Classical.decEq ι) _) G = G⁻¹ :=
    frame17_matrix_inv_decEq_eq G
  have h2 : @Matrix.det I (Classical.decEq I) _ _ _ (P * G⁻¹ * Pᴴ) = (P * G⁻¹ * Pᴴ).det :=
    frame17_matrix_det_decEq_eq _
  rw [h1, h2, h]

open ComplexOrder in
private lemma frameLogGram_stack_orth_symTotal {n d₁ d₂ : ℕ} {ιH : Type*} [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (A : Matrix (Fin d₁) (Fin (n + 1) ⊕ ιH) ℂ) (hA_li : LinearIndependent ℂ A.row)
    (hA_supp : ∀ i j, A i j ≠ 0 → blockOfCoord eB j < b)
    (R : Matrix (Fin d₂) (Fin (n + 1) ⊕ ιH) ℂ) (hR_li : LinearIndependent ℂ R.row)
    (hR_supp : ∀ i j, R i j ≠ 0 → blockOfCoord eB j = b) :
    let G := symTotalColMetric n ιH L
    let S : Matrix (Fin (d₁ + d₂)) (Fin (n + 1) ⊕ ιH) ℂ :=
      Matrix.of fun i j => Fin.addCases (motive := fun _ => ℂ) (fun i₁ => A i₁ j) (fun i₂ => R i₂ j) i
    frameLogGram G S = frameLogGram G A + frameLogGram G R := by
  intro G S
  have hG_pos : G.PosDef := symTotalColMetric_posDef n ιH hL
  have hGA_ne : (A * G⁻¹ * Aᴴ).det ≠ 0 :=
    (hG_pos.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hA_li)).det_pos.ne'
  have hGR_ne : (R * G⁻¹ * Rᴴ).det ≠ 0 :=
    (hG_pos.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hR_li)).det_pos.ne'
  have horth12 : A * G⁻¹ * Rᴴ = 0 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j₂ _ => ?_
    by_cases hR0 : R i₂ j₂ = 0
    · simp [hR0]
    · have hb2 : blockOfCoord eB j₂ = b := hR_supp i₂ j₂ hR0
      have hinner : ∑ j₁, A i₁ j₁ * G⁻¹ j₁ j₂ = 0 :=
        Finset.sum_eq_zero fun j₁ _ => by
          by_cases hA0 : A i₁ j₁ = 0
          · simp [hA0]
          · have hb1 : blockOfCoord eB j₁ < b := hA_supp i₁ j₁ hA0
            rw [symTotalColMetric_inv_apply_ne_block hL eB (by rw [hb2]; exact hb1.ne), mul_zero]
      rw [hinner, zero_mul]
  have horth21 : R * G⁻¹ * Aᴴ = 0 := by
    have hH : (A * G⁻¹ * Rᴴ)ᴴ = 0 := by rw [horth12, Matrix.conjTranspose_zero]
    have hinvH : G⁻¹ᴴ = G⁻¹ := hG_pos.inv.isHermitian.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hinvH, ← Matrix.mul_assoc] at hH
    exact hH
  have hdet_eq : (S * G⁻¹ * Sᴴ).det = (A * G⁻¹ * Aᴴ).det * (R * G⁻¹ * Rᴴ).det := by
    let e := finSumFinEquiv (m := d₁) (n := d₂)
    have hsub : (S * G⁻¹ * Sᴴ).submatrix e e =
        Matrix.fromBlocks (A * G⁻¹ * Aᴴ) 0 0 (R * G⁻¹ * Rᴴ) := by
      ext (i₁ | i₂) (k₁ | k₂)
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, finSumFinEquiv_apply_left,
          Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply, Fin.addCases_left]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.mul_apply, Matrix.conjTranspose_apply, S,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        exact congrFun (congrFun horth12 i₁) k₂
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.mul_apply, Matrix.conjTranspose_apply, S,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        exact congrFun (congrFun horth21 i₂) k₁
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, finSumFinEquiv_apply_right,
          Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply, Fin.addCases_right]
    have hd := Matrix.det_reindex_self e.symm (S * G⁻¹ * Sᴴ)
    change ((S * G⁻¹ * Sᴴ).submatrix e e).det = (S * G⁻¹ * Sᴴ).det at hd
    rw [← hd, hsub, Matrix.det_fromBlocks_zero₂₁]
  have hS_fg : frameLogGram G S = Real.log ‖(A * G⁻¹ * Aᴴ).det * (R * G⁻¹ * Rᴴ).det‖ / 2 :=
    frameLogGram_eq_of_det G S _ (by convert hdet_eq)
  have hA_fg : frameLogGram G A = Real.log ‖(A * G⁻¹ * Aᴴ).det‖ / 2 :=
    frameLogGram_eq_of_det G A _ (by convert rfl)
  have hR_fg : frameLogGram G R = Real.log ‖(R * G⁻¹ * Rᴴ).det‖ / 2 :=
    frameLogGram_eq_of_det G R _ (by convert rfl)
  rw [hS_fg, hA_fg, hR_fg, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hGA_ne) (norm_ne_zero_iff.mpr hGR_ne), add_div]

lemma prependBlockRows_logVolume_symTotal {κ : Type*} [Fintype κ] {n : ℕ} {ιH : Type*} [Fintype ιH]
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.det = 1)
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) (b : Fin (1 + Fintype.card ιH))
    (Q : FrameQuotient κ (Fin (n + 1) ⊕ ιH))
    (hQ_supp : ∀ σ i j, Q.rows σ i j ≠ 0 → blockOfCoord eB j = b) :
    (prependBlockRows eB b Q hQ_supp).logVolume (fun _ => symTotalColMetric n ιH L) =
      Q.logVolume (fun _ => symTotalColMetric n ιH L) := by
  unfold FrameQuotient.logVolume
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hA_supp : ∀ i j, precRowMat (n := n) eB b i j ≠ 0 → blockOfCoord eB j < b := by
    intro i j hne
    dsimp only [precRowMat, Matrix.of_apply] at hne
    split_ifs at hne with heq
    · have hmem := ((precCols (n := n) eB b).equivFin.symm i).2
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · exact absurd rfl hne
  have hQinit_supp : ∀ i j, Q.initial σ i j ≠ 0 → blockOfCoord eB j = b :=
    fun i j hne => hQ_supp σ (Fin.castAdd Q.rank i) j hne
  have hrows_eq : frameLogGram (symTotalColMetric n ιH L) ((prependBlockRows eB b Q hQ_supp).rows σ) =
      frameLogGram (symTotalColMetric n ιH L) (precRowMat (n := n) eB b) +
      frameLogGram (symTotalColMetric n ιH L) (Q.rows σ) := by
    let eCast : Fin ((precCols (n := n) eB b).card + Q.baseRank + Q.rank) ≃
        Fin ((precCols (n := n) eB b).card + (Q.baseRank + Q.rank)) :=
      finCongr (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
    let S_mat : Matrix (Fin ((precCols (n := n) eB b).card + (Q.baseRank + Q.rank)))
        (Fin (n + 1) ⊕ ιH) ℂ :=
      Matrix.of fun i j => Fin.addCases (motive := fun _ => ℂ)
        (fun i₁ => precRowMat (n := n) eB b i₁ j) (fun i₂ => Q.rows σ i₂ j) i
    let P_rows : Matrix (Fin ((precCols (n := n) eB b).card + Q.baseRank + Q.rank))
        (Fin (n + 1) ⊕ ιH) ℂ :=
      (prependBlockRows eB b Q hQ_supp).rows σ
    have hdet : (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ).det =
        (S_mat * (symTotalColMetric n ιH L)⁻¹ * S_matᴴ).det := by
      have hre : Matrix.reindex eCast eCast
          (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ) =
          S_mat * (symTotalColMetric n ιH L)⁻¹ * S_matᴴ := by
        ext i k
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun j₁ _ => congrArg₂ (fun x y : ℂ => x * y) ?_ ?_
        · refine Finset.sum_congr rfl fun j₂ _ => congrArg₂ (fun x y : ℂ => x * y) ?_ rfl
          have hcc : Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
              (eCast.symm i) = i := Fin.ext rfl
          change Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j₂)
              (fun i₂ => Q.rows σ i₂ j₂)
              (Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank) (eCast.symm i)) =
            Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j₂)
              (fun i₂ => Q.rows σ i₂ j₂) i
          rw [hcc]
        · congr 1
      calc (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ).det
          = (Matrix.reindex eCast eCast
              (P_rows * (symTotalColMetric n ιH L)⁻¹ * P_rowsᴴ)).det :=
            (Matrix.det_reindex_self eCast _).symm
        _ = (S_mat * (symTotalColMetric n ιH L)⁻¹ * S_matᴴ).det := congrArg Matrix.det hre
    have hfg : frameLogGram (symTotalColMetric n ιH L) P_rows =
        frameLogGram (symTotalColMetric n ιH L) S_mat := by
      rw [frameLogGram_eq_of_det _ _ _ (by convert hdet), frameLogGram_eq_of_det _ _ _ (by convert rfl)]
    rw [show frameLogGram (symTotalColMetric n ιH L) ((prependBlockRows eB b Q hQ_supp).rows σ) =
        frameLogGram (symTotalColMetric n ιH L) P_rows from rfl, hfg]
    exact frameLogGram_stack_orth_symTotal hL eB b (precRowMat (n := n) eB b)
      (precRowMat_linearIndependent eB b) hA_supp (Q.rows σ) (Q.independent σ) (hQ_supp σ)
  have hinit_eq : frameLogGram (symTotalColMetric n ιH L) ((prependBlockRows eB b Q hQ_supp).initial σ) =
      frameLogGram (symTotalColMetric n ιH L) (precRowMat (n := n) eB b) +
      frameLogGram (symTotalColMetric n ιH L) (Q.initial σ) := by
    have hmat_eq : (prependBlockRows eB b Q hQ_supp).initial σ =
        Matrix.of fun i j => Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := n) eB b i₁ j) (fun i₂ => Q.initial σ i₂ j) i := by
      ext i j
      simp only [FrameQuotient.initial, prependBlockRows, Matrix.submatrix_apply, id_eq]
      refine Fin.addCases (motive := fun i =>
          Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ i₂ j)
            (Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank) (Fin.castAdd Q.rank i)) =
          Fin.addCases (motive := fun _ => ℂ) (fun i₁ => precRowMat (n := n) eB b i₁ j)
            (fun i₂ => Q.rows σ (Fin.castAdd Q.rank i₂) j) i)
        (fun i₁ => by
          have hc : Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
              (Fin.castAdd Q.rank (Fin.castAdd Q.baseRank i₁)) =
              Fin.castAdd (Q.baseRank + Q.rank) i₁ := Fin.ext rfl
          rw [hc, Fin.addCases_left, Fin.addCases_left])
        (fun i₂ => by
          have hc : Fin.cast (add_assoc (precCols (n := n) eB b).card Q.baseRank Q.rank)
              (Fin.castAdd Q.rank (Fin.natAdd (precCols (n := n) eB b).card i₂)) =
              Fin.natAdd (precCols (n := n) eB b).card (Fin.castAdd Q.rank i₂) := Fin.ext rfl
          rw [hc, Fin.addCases_right, Fin.addCases_right]) i
    rw [hmat_eq]
    exact frameLogGram_stack_orth_symTotal hL eB b (precRowMat (n := n) eB b)
      (precRowMat_linearIndependent eB b) hA_supp (Q.initial σ) (Q.independent_initial σ) hQinit_supp
  linarith

/-- Block quotient projected off all preceding blocks in the `eB` ordering (`spectral-main.tex` §8.4). -/
def orderedBlockQuotient (E : Type*) [Field E] [NumberField E] (n : ℕ) {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH) :
    Option ιH → FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH)
  | none => prependBlockRows eB (eB.symm none) (symBlockQuotient E n ιH) fun _ i j hne => by
      cases j with
      | inl k => rfl
      | inr h => exfalso; exact hne rfl
  | some h => prependBlockRows eB (eB.symm (some h)) (scalarBlockQuotient E n h) fun _ i j hne => by
      dsimp only [scalarBlockQuotient, Matrix.of_apply] at hne
      split_ifs at hne with heq
      · rw [heq]; rfl
      · exact absurd rfl hne

/-- Symmetric flag quotient projected off all blocks preceding `none` in the `eB` ordering
and all higher-weight monomial flag rows (`spectral-main.tex` §8.5). -/
def orderedSymFlagQuotient (E : Type*) [Field E] [NumberField E] (n : ℕ) {ιH : Type*} [Fintype ιH]
    (eB : Fin (1 + Fintype.card ιH) ≃ Option ιH)
    (P : Matrix (Fin 2) (Fin 2) E) (hP : P.det = 1) (k : Fin (n + 1)) :
    FrameQuotient (E →+* ℂ) (Fin (n + 1) ⊕ ιH) :=
  prependBlockRows eB (eB.symm none) (symFlagQuotient E n ιH P hP k) fun _ i j hne => by
    cases j with
    | inl k' => rfl
    | inr h => exfalso; exact hne rfl

/-- Complete concrete arithmetic + metric-flag frame package at `(n, k)` for OEIS A274721.
Packages the genuine cyclotomic extension `EM k M`, the low-cost `SymPresentationResult`,
the `MetricFlagResult`, the `SymTransferInputs`, the `FiniteFrame`, the exact `Realizes`
property, and the `HalfMassStable` rank-two symmetric block on `EM k M`. -/
structure PresentedFrame17 (n k : ℕ) where
  q : Partition17
  M : ℕ
  hM_prime : M.Prime
  hM_odd : M ≠ 2
  hM_unram : M ∉ (baseFieldDataE0 k).ramifiedPrimes
  hM_large : max 5 (M_val k + 1) ≤ M
  c : q.Classes ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram)
  m : ℕ
  J : ℕ
  K : ℕ
  hm : 1 ≤ m
  hJ : 1 ≤ J
  hK : 1 ≤ K
  pres : q.Packet c m J K
  hΛ : pres.Λ = Λ_unif ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) q.N J K
  hcost : pres.cost ≤ 1 *
    ((Fintype.card ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram).G : ℝ) *
      (dynkinIndex (2 * m) : ℝ))
  P_cls : c.Cls → Matrix (Fin 2) (Fin 2) (EM k M)
  hP_cls_eq : ∀ (g : ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram).G)
      (i : Fin q.N),
    P_cls (c.cls (g, i)) =
      (markMatEM k M).map ((galEMEquivF k hM_prime hM_odd hM_unram).symm g)⁻¹.toRingHom
  mfr : MetricFlagResult (EM k M) ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram)
    q.core q.trace q.orders q.orders c.cls pres hexMat P_cls
  S_P : Finset Nat.Primes
  h2_mem : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S_P
  h3_mem : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ S_P
  hMval_mem : ∀ p : Nat.Primes, p.val ∣ M_val k → p ∈ S_P
  hdiscr_mem : ∀ p : Nat.Primes, p.val ∣ (NumberField.discr (EM k M)).natAbs → p ∈ S_P
  ht_mem : ∀ p : Nat.Primes, C_p0 p.val (fun u => (q.t u : ℝ)) ≠ 0 → p ∈ S_P
  hmark_mem : ∀ v : FinPlace (E0 k),
    Real.log (max (v.abv (markP k 0)) (v.abv (markP k 1))) ≠ 0 → v.resPrime ∈ S_P
  V_set : Finset (FinPlace (EM k M))
  hV_set : V_set = S_P.biUnion (fun p : Nat.Primes => pPlaces (EM k M) p.val)
  X : SymTransferInputs (2 * m)
    (Fintype.card ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram).G)
    ↥V_set pres.ιP pres.ιH
  frame : X.FiniteFrame (EM k M) (Fin (2 * m + 1) ⊕ pres.ιH) (↥V_set × Fin (2 * m + 1))
  hframe_rows : frame.rows = mfr.M
  hframe_G : frame.G = fun _ => symTotalColMetric (2 * m) pres.ιH hexMat
  hframe_block : ∀ h, frame.block h = orderedBlockQuotient (EM k M) (2 * m) mfr.blockEquiv h
  hframe_flag : ∀ p, frame.flag p = orderedSymFlagQuotient (EM k M) (2 * m) mfr.blockEquiv
    (flagMatEM k M p.1.1) (flagMatEM_det k M p.1.1) p.2
  hframe_weight : ∀ p, frame.weight p = X.n_v p.1 * X.w_v p.1 * ((p.2.val : ℝ) - (m : ℝ))
  hX_n_v : ∀ v : ↥V_set, X.n_v v = v.1.place.weight
  hX_G_v : ∀ v : ↥V_set,
    X.G_v v = placeW k (v.1.comap (embE0ToEM k M)) - C_p0 v.1.resPrime.val aProfile / 2
  hX_w_v : ∀ v : ↥V_set, X.w_v v = placeWeight k (v.1.comap (embE0ToEM k M))
  hX_h_alpha : ∀ v : ↥V_set,
    X.h_alpha v = hHex ((placeFlag k (v.1.comap (embE0ToEM k M))).alphaK (E0 k))
  hX_δ_v : ∀ v : ↥V_set, X.δ_v v = differentVal v.1.resPrime (EM k M)
  hX_repCorr : ∀ v : ↥V_set,
    X.repCorr_v v = -markMass * Real.log (max (v.1.abv (markPE k M 0)) (v.1.abv (markPE k M 1)))
  hX_C_p0_nt : ∀ v : ↥V_set,
    X.C_p0_nt v = C_p0 v.1.resPrime.val (fun u => (2 * m : ℝ) * (q.t u : ℝ))
  hX_D_E : X.D_E = D_E ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram)
  hX_Δ_sym : X.Δ_sym = (2 * m : ℝ) * (R_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  hX_B_sym : X.B_sym =
    (Fintype.card ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram).G : ℝ) *
    (symRank (2 * m) : ℝ) *
    (2 * m : ℝ) * (B_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  hX_G_sym : X.G_sym_val = G_sym (2 * m)
  hX_L_inf : X.L_inf = mfr.L_inf
  hX_D_mult : X.D_mult_int = mfr.D_mult_int
  hX_logLambda : X.logLambda = Real.log pres.Λ
  hX_R_pkt : ∀ j, X.R_pkt j = R_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_pkt j)
  hX_B_pkt : ∀ j, X.B_pkt j = B_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_pkt j)
  hX_C_pkt : ∀ j, X.C_pkt j = C_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_pkt j)
  hX_leaf : ∀ j, X.leafEnergySum j =
    ∑ l : Fin pres.D.numLeaves,
      W_energy ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.d_leaf j l) /
        pres.D.leafShare l
  hX_R_sc : ∀ h, X.R_sc h = R_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_sc h)
  hX_B_sc : ∀ h, X.B_sc h = B_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_sc h)
  hX_C_sc : ∀ h, X.C_sc h = C_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram) (pres.q_sc h)
  hX_qSqInt :
    (Fintype.card ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram).G : ℝ) * X.qSqInt =
      ∑ k_idx : Fin (2 * m + 1),
        R2_slot ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram)
          (symTargetProfile ((baseFieldDataE0 k).adjoinCyclotomic M hM_prime hM_odd hM_unram)
            q.core q.trace q.orders m k_idx)
  hX_markHeight : X.markHeightInt = markMass * hHex (markP k)
  hX_W_Q : X.A_real_t + X.B_t * X.R_t - X.C_p0_t_sum = W_Q (fun u => (q.t u : ℝ))
  hX_archCost : X.C_P_val + X.D_P_val ≤ C_P_diag + D_P_max
  hrealizes : ∀ h : frame.CalibratedGraphs, pres.Realizes (frame.transfer_of_calibrated_graphs h)

/-- Canonical `CyclotomicFieldData` attached to `pf : PresentedFrame17 n k`. -/
abbrev PresentedFrame17.F_data {n k : ℕ} (pf : PresentedFrame17 n k) : CyclotomicFieldData :=
  (baseFieldDataE0 k).adjoinCyclotomic pf.M pf.hM_prime pf.hM_odd pf.hM_unram

/-- Existence of the concrete `PresentedFrame17 n k` at every `(n, k)`. -/
theorem exists_presentedFrame17 (n k : ℕ) : Nonempty (PresentedFrame17 n k) := by
  let q : Partition17 := Classical.choice partition17_exists
  let F₀ : BaseFieldData := baseFieldDataE0 k
  -- Construct unmerged classes separating every automorphism `g ∈ F_data.G`
  obtain ⟨J, M₀, hJ, hM⟩ := prop_E_presentation_cost q.core q.trace q.orders q.orders
    (fun _ => le_rfl) q.dom (2 * Fintype.card F₀.G) zero_lt_one
  obtain ⟨M, hM_prime, hM_odd, hM_unram, hM_bd⟩ :=
    exists_large_odd_prime_notMem F₀.ramifiedPrimes (max (max 5 (M_val k + 1)) M₀)
  have hM_large : max 5 (M_val k + 1) ≤ M := (le_max_left _ _).trans hM_bd
  let F_data := F₀.adjoinCyclotomic M hM_prime hM_odd hM_unram
  obtain ⟨K, hK, hL⟩ := hM F_data ((le_max_right _ _).trans hM_bd)
    (fun z => (F₀.card_clusterSet_adjoinCyclotomic M hM_prime hM_odd hM_unram z).le)
  -- Use `lem_E_unmerged` with `Mark := F_data.G`, `act := (· * ·)`, `mark := fun _ => 1`
  -- so `cls (g, i) = cls (g', i') → g = g'` for EVERY `(g, i)` and `(g', i')`!
  obtain ⟨Cls, decCls, cls_fn, hvalidG, hexactG⟩ :=
    lem_E_unmerged F_data q.core (fun g m : F_data.G => g * m)
      (fun i => (q.orders i : ℝ)) (fun _ => (1 : F_data.G))
  have hCP_eq : C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => (1 : F_data.G)) =
      C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ()) := by
    simp [C_P_form]
  let c : q.Classes F_data :=
    { Cls := Cls
      decEq := decCls
      cls := cls_fn
      valid :=
        { same_comp := hvalidG.same_comp
          same_line := fun _ _ _ _ _ => rfl
          single_or_side_uniform := hvalidG.single_or_side_uniform
          unmarked_singleton := hvalidG.unmarked_singleton }
      exact_cost := by rw [hexactG, hCP_eq]; rfl }
  have hcls_fst : ∀ (s z : F_data.G × Fin q.N), c.cls s = c.cls z → s.1 = z.1 := by
    intro s z hcz
    by_cases hs : (q.orders s.2 : ℝ) = 0
    · exact congrArg Prod.fst (hvalidG.unmarked_singleton s z hs hcz)
    · by_cases hz : (q.orders z.2 : ℝ) = 0
      · exact (congrArg Prod.fst (hvalidG.unmarked_singleton z s hz hcz.symm)).symm
      · have hline := hvalidG.same_line s z hcz hs hz
        simp only [mul_one] at hline
        exact inv_injective hline
  let classG : c.Cls → F_data.G := fun c_idx =>
    if h : ∃ s : F_data.G × Fin q.N, c.cls s = c_idx then h.choose.1 else 1
  have hclassG_apply : ∀ (g : F_data.G) (i : Fin q.N), classG (c.cls (g, i)) = g := by
    intro g i
    have hex : ∃ s : F_data.G × Fin q.N, c.cls s = c.cls (g, i) := ⟨(g, i), rfl⟩
    dsimp only [classG]
    rw [dite_eq_left hex]
    exact hcls_fst hex.choose (g, i) hex.choose_spec
  let Λ : ℝ := Λ_unif F_data q.N J K
  have hΛ2 : (2 : ℝ) ≤ Λ := Λ_unif_ge_two F_data q.N J K
  have hΛ1 : (1 : ℝ) ≤ Λ := by linarith
  have hΛsq : (2 : ℝ) ≤ Λ ^ 2 := by nlinarith
  obtain ⟨m₀, hm₀, hm_all⟩ := hL Λ hΛ1 hΛsq
  obtain ⟨pres, hΛ_eq, hcost⟩ := hm_all m₀ le_rfl (fun _ (_ : Unit) => ()) (fun _ => ()) c.cls c.valid
  let P_cls : c.Cls → Matrix (Fin 2) (Fin 2) (EM k M) := fun c_idx =>
    (markMatEM k M).map ((galEMEquivF k hM_prime hM_odd hM_unram).symm (classG c_idx))⁻¹.toRingHom
  have hP_cls_det : ∀ c_idx : c.Cls, (P_cls c_idx).det = 1 := fun c_idx => by
    dsimp only [P_cls]
    set σ₀ : Gal(EM k M / ℚ) := ((galEMEquivF k hM_prime hM_odd hM_unram).symm (classG c_idx))⁻¹
    change ((σ₀.toRingHom).mapMatrix (markMatEM k M)).det = 1
    rw [← RingHom.map_det, markMatEM_det k M, map_one]
  have hP_cls_eq : ∀ (g : F_data.G) (i : Fin q.N),
      P_cls (c.cls (g, i)) =
        (markMatEM k M).map ((galEMEquivF k hM_prime hM_odd hM_unram).symm g)⁻¹.toRingHom :=
    fun g i => by dsimp only [P_cls]; rw [hclassG_apply g i]
  obtain ⟨mfr⟩ := exists_metric_flag_presentation (EM k M) F_data q.core q.trace q.orders q.orders
    c.cls hJ (fun _ => le_rfl) q.dom pres hexMat hexMat_det P_cls hP_cls_det
  have h_unram_discr : ¬ (M : ℤ) ∣ NumberField.discr (E0 k) :=
    (not_mem_ramifiedPrimes_E0_iff k M hM_prime).mp hM_unram
  -- Build finite prime set `S_P` covering 2, 3, `M_val k`, `discr (EM k M)`, `q.t` contact, and `markP`
  have ht_stepC : IsStepProfile (fun u => ((q.t u : ℝ) : ℂ)) := (q.step.cast_real).toComplex
  obtain ⟨a_t, b_t, _, ha_t, hab_t, _, hsupp_t, _⟩ := ht_stepC.exists_support_bounds
  obtain ⟨P_t, hP_t⟩ := exists_nat_gt (b_t / a_t)
  have ht_zero_ge : ∀ p : ℕ, P_t ≤ p → C_p0 p (fun u => (q.t u : ℝ)) = 0 := fun p hp => by
    have hba : b_t / a_t ≤ (p : ℝ) := hP_t.le.trans (Nat.cast_le.mpr hp)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 < b_t / a_t := (one_lt_div ha_t).mpr hab_t
      linarith
    have hK0 : ∀ {y : ℝ}, b_t / a_t ≤ y →
        K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) y = 0 := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (ha_t.trans hab_t) ha_t) hy
      unfold K_corr
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
      by_cases hu_mem : u ∈ Set.Ico a_t b_t
      · have huy : u / y ∉ Set.Ico a_t b_t := fun h => by
          have h1 : a_t * y ≤ u := (le_div_iff₀ hy_pos).mp h.1
          have h2 : b_t ≤ y * a_t := (div_le_iff₀ ha_t).mp hy
          linarith [hu_mem.2]
        dsimp only; rw [hsupp_t (u / y) huy, zero_mul, zero_div]
      · dsimp only; rw [hsupp_t u hu_mem, star_zero, mul_zero, zero_div]
    unfold C_p0 C_p0_inner
    have htsum : (∑' j : ℕ, (1 / 2 : ℂ) *
        (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1)) +
          star (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1))))) = 0 := by
      have hzero : ∀ j : ℕ, (1 / 2 : ℂ) *
          (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1)) +
            star (K_corr (fun u => ((q.t u : ℝ) : ℂ)) (fun u => ((q.t u : ℝ) : ℂ)) ((p : ℝ) ^ (j + 1)))) = 0 :=
        fun j => by
          have hpow : b_t / a_t ≤ (p : ℝ) ^ (j + 1) :=
            hba.trans ((pow_one (p : ℝ)).symm.trans_le (pow_le_pow_right₀ hp1 (Nat.succ_pos j)))
          rw [hK0 hpow, star_zero, add_zero, mul_zero]
      simp_rw [hzero, tsum_zero]
    rw [htsum, mul_zero, Complex.zero_re]
  have hmark_supp_fin :
      (Function.support (fun v : FinPlace (E0 k) =>
        Real.log (max (v.abv (markP k 0)) (v.abv (markP k 1))))).Finite := by
    have h := hasFiniteSupport_fin_log_max (K := E0 k) (markP_ne_zero k)
    refine h.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv ⊢
    exact mul_ne_zero v.place.weight_pos.ne' hv
  let P_nat : Finset ℕ :=
    insert 2 (insert 3 ((M_val k).primeFactors ∪ (NumberField.discr (EM k M)).natAbs.primeFactors ∪
      Finset.range P_t ∪ hmark_supp_fin.toFinset.image (fun v => v.resPrime.val)))
  let S_P : Finset Nat.Primes :=
    (P_nat.filter Nat.Prime).attach.image (fun p => (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : Nat.Primes))
  have hmem_SP : ∀ p : Nat.Primes, p.val ∈ P_nat → p ∈ S_P := fun p hp =>
    Finset.mem_image.mpr ⟨⟨p.val, Finset.mem_filter.mpr ⟨hp, p.property⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩
  have h2_mem : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S_P :=
    hmem_SP _ (Finset.mem_insert_self _ _)
  have h3_mem : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ S_P :=
    hmem_SP _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hMval_mem : ∀ p : Nat.Primes, p.val ∣ M_val k → p ∈ S_P := fun p hd =>
    hmem_SP p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.property, hd, M_val_ne_zero k⟩))))))
  have hdiscr_mem : ∀ p : Nat.Primes, p.val ∣ (NumberField.discr (EM k M)).natAbs → p ∈ S_P :=
    fun p hd => hmem_SP p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨p.property, hd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩))))))
  have ht_mem : ∀ p : Nat.Primes, C_p0 p.val (fun u => (q.t u : ℝ)) ≠ 0 → p ∈ S_P := fun p hne => by
    have hlt : p.val < P_t := by
      by_contra hge
      exact hne (ht_zero_ge p.val (not_lt.mp hge))
    exact hmem_SP p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr hlt)))))
  have hmark_mem : ∀ v : FinPlace (E0 k),
      Real.log (max (v.abv (markP k 0)) (v.abv (markP k 1))) ≠ 0 → v.resPrime ∈ S_P := fun v hne =>
    hmem_SP v.resPrime (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hmark_supp_fin.mem_toFinset.mpr hne, rfl⟩))))
  let V_set : Finset (FinPlace (EM k M)) := S_P.biUnion (fun p : Nat.Primes => pPlaces (EM k M) p.val)
  let e : ℕ := Fintype.card F_data.G
  have he_pos : 0 < e := Fintype.card_pos_iff.mpr ⟨1⟩
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  have h2m_pos : 0 < 2 * m₀ := by omega
  let πE : ↥V_set → FinPlace (E0 k) := fun v => v.1.comap (embE0ToEM k M)
  let qSqInt : ℝ := ∑ k_idx : Fin (2 * m₀ + 1),
    (R_int (fun u => ((symTargetProfile F_data q.core q.trace q.orders m₀ k_idx 1 u ^ 2 : ℝ) : ℂ))).re
  let R_t : ℝ := (R_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  let B_t : ℝ := (B_int (fun u => (SymPresentationResult.traceStep q.core q.trace u : ℂ))).re
  let A_real_t : ℝ := A_real (SymPresentationResult.traceStep q.core q.trace)
  let C_p0_t_sum : ℝ := ∑ p ∈ S_P, C_p0 p.val (fun u => (q.t u : ℝ))
  let repCorr_v : ↥V_set → ℝ := fun v =>
    -markMass * Real.log (max (v.1.abv (markPE k M 0)) (v.1.abv (markPE k M 1)))
  let G_v : ↥V_set → ℝ := fun v =>
    placeW k (πE v) - C_p0 v.1.resPrime.val aProfile / 2
  let C_p0_nt : ↥V_set → ℝ := fun v =>
    C_p0 v.1.resPrime.val (fun u => (2 * m₀ : ℝ) * (q.t u : ℝ))
  let δ_v : ↥V_set → ℝ := fun v => differentVal v.1.resPrime (EM k M)
  let D_v_sym : ↥V_set → ℝ := fun v =>
    (e : ℝ) * ((dynkinIndex (2 * m₀) : ℝ) * (G_v v + repCorr_v v) +
      (symRank (2 * m₀) : ℝ) * C_p0_nt v + (δ_v v / 2) * qSqInt)
  -- Key identity 1: `∑ v, n_v * δ_v = D_E F_data`
  have h_discr : ∑ v : ↥V_set, v.1.place.weight * δ_v v = D_E F_data := by
    have hfib : ∑ v : ↥V_set, v.1.place.weight * δ_v v =
        ∑ p ∈ S_P, differentVal p (EM k M) := by
      have hmap : ∀ v : ↥V_set, v.1.resPrime ∈ S_P := fun v => by
        obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp v.2
        have hpeq : v.1.resPrime = p := Subtype.ext (mem_pPlaces.mp hvp)
        rwa [hpeq]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : ↥V_set => v.1.resPrime)
        (t := S_P) (fun v _ => hmap v)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => v.1.resPrime = p),
          v.1.place.weight * δ_v v =
          (∑ v : ↥V_set, if v.1.resPrime = p then v.1.place.weight else 0) *
            differentVal p (EM k M) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [δ_v]; rw [(Finset.mem_filter.mp hv).2]
      rw [hterm, sum_weight_V_fiber_prime k M S_P hp, one_mul]
    rw [hfib, D_E_adjoinCyclotomic_E0_eq_logRootDiscr k hM_prime hM_odd hM_unram,
      ← sum_differentVal_eq_logRootDiscr (EM k M)]
    symm
    refine Finset.sum_bij_ne_zero (fun q _ _ => (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes))
      (fun q _ _ => hdiscr_mem ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
        (Nat.dvd_of_mem_primeFactors q.2))
      (fun q₁ _ _ q₂ _ _ h => Subtype.ext (congrArg (fun x : Nat.Primes => x.val) h))
      (fun p hp hne => ?_)
      (fun _ _ _ => rfl)
    have hdvd : p.val ∣ (NumberField.discr (EM k M)).natAbs := by
      by_contra hndvd
      have hfac0 : (NumberField.discr (EM k M)).natAbs.factorization p.val = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      apply hne
      rw [differentVal_eq_factorization, hfac0, Nat.cast_zero, zero_mul, zero_div]
    have hmem : p.val ∈ (NumberField.discr (EM k M)).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.property, hdvd, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩
    exact ⟨⟨p.val, hmem⟩, Finset.mem_attach _ _, hne, Subtype.ext rfl⟩
  -- Key identity 2: `∑ v, n_v * C_p0_nt v = (2*m)^2 * C_p0_t_sum`
  have h_C_p0_nt_sum : ∑ v : ↥V_set, v.1.place.weight * C_p0_nt v =
      ((2 * m₀ : ℕ) : ℝ) ^ 2 * C_p0_t_sum := by
    have hmap : ∀ v : ↥V_set, v.1.resPrime ∈ S_P := fun v => by
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp v.2
      rwa [show v.1.resPrime = p from Subtype.ext (mem_pPlaces.mp hvp)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : ↥V_set => v.1.resPrime)
      (t := S_P) (fun v _ => hmap v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hscale : C_p0 p.val (fun u => (2 * m₀ : ℝ) * (q.t u : ℝ)) =
        ((2 * m₀ : ℕ) : ℝ) ^ 2 * C_p0 p.val (fun u => (q.t u : ℝ)) := by
      have := C_p0_scale p.val ((2 * m₀ : ℕ) : ℝ) (fun u => (q.t u : ℝ))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => v.1.resPrime = p),
        v.1.place.weight * C_p0_nt v =
        (∑ v : ↥V_set, if v.1.resPrime = p then v.1.place.weight else 0) *
          C_p0 p.val (fun u => (2 * m₀ : ℝ) * (q.t u : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp only [C_p0_nt]; rw [(Finset.mem_filter.mp hv).2]
    rw [hterm, sum_weight_V_fiber_prime k M S_P hp, one_mul, hscale]
  -- Key identity 3: `markHeightInt = markMass * hHex (markP k)`
  have hmarkLogNorm_eq : mfr.markLogNormInt =
      markMass * (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j)))) := by
    rw [mfr.hmarkLogNormInt_def]
    have hconst : ∀ c_idx : c.Cls, mfr.markLogNorm c_idx =
        (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j)))) := fun c_idx => by
      rw [mfr.hmarkLogNorm_def]
      set σ₀ : Gal(EM k M / ℚ) := ((galEMEquivF k hM_prime hM_odd hM_unram).symm (classG c_idx))⁻¹
      let eτ : (EM k M →+* ℂ) ≃ (EM k M →+* ℂ) :=
        { toFun := fun τ => τ.comp σ₀.toRingHom
          invFun := fun τ => τ.comp σ₀⁻¹.toRingHom
          left_inv := fun τ => by ext x; simp
          right_inv := fun τ => by ext x; simp }
      have hmap_eq : ∀ τ : EM k M →+* ℂ,
          (P_cls c_idx).map τ = (markMatEM k M).map (eτ τ) := fun τ => by
        ext i j; rfl
      simp_rw [hmap_eq]
      rw [Equiv.sum_comp eτ (fun τ : EM k M →+* ℂ =>
        Real.log (Real.sqrt
          (‖((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 0‖ ^ 2 +
           ‖((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 1‖ ^ 2)))]
      have hterm : ∀ τ : EM k M →+* ℂ,
          Real.log (Real.sqrt
            (‖((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 0‖ ^ 2 +
             ‖((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 1‖ ^ 2)) =
          (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => τ (embE0ToEM k M (markP k j)))) := fun τ => by
        have hnorm : ‖((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 0‖ ^ 2 +
            ‖((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 1‖ ^ 2 =
            hexNormSq (fun j => τ (embE0ToEM k M (markP k j))) := by
          unfold hexNormSq rowNormSq
          have heq : ∀ j : Fin 2,
              ((markMatEM k M).map τ * hexMat.map Complex.ofReal) 0 j =
              ((fun i => τ (embE0ToEM k M (markP k i))) ᵥ* hexMat.map Complex.ofReal) j := fun j => by
            simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
              markMatEM_row0, Fin.sum_univ_two]
          rw [heq 0, heq 1]
        rw [hnorm, Real.log_sqrt (hexNormSq_nonneg _)]; ring
      simp_rw [hterm]
      rw [archAvg_embE0ToEM k hM_prime h_unram_discr
        (fun z => (1 / 2 : ℝ) * Real.log (hexNormSq z)) (markP k)]
      simp [Finset.expect_eq_sum_div_card]
    simp_rw [hconst, mul_right_comm _ (𝔼 _ : E0 k →+* ℂ, _), ← Finset.sum_mul,
      sum_orders_pieceMass_eq_markMass q]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    exact mul_div_cancel_left₀ _ he_ne
  have hmarkFin_eq : -∑ v : ↥V_set, v.1.place.weight * repCorr_v v =
      markMass * ∑ᶠ w : FinPlace (E0 k),
        w.place.weight * Real.log (max (w.abv (markP k 0)) (w.abv (markP k 1))) := by
    have hneg : -∑ v : ↥V_set, v.1.place.weight * repCorr_v v =
        markMass * ∑ v : ↥V_set,
          v.1.place.weight * Real.log (max ((πE v).abv (markP k 0)) ((πE v).abv (markP k 1))) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [repCorr_v, πE, markPE]
      rw [FinPlace.abv_comap, FinPlace.abv_comap]
      ring
    rw [hneg]
    congr 1
    let W_set : Finset (FinPlace (E0 k)) := S_P.biUnion (fun p : Nat.Primes => pPlaces (E0 k) p.val)
    have hmap : ∀ v : ↥V_set, πE v ∈ W_set := fun v => by
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp v.2
      refine Finset.mem_biUnion.mpr ⟨p, hp, mem_pPlaces.mpr ?_⟩
      dsimp only [πE]
      rw [FinPlace.resPrime_comap]
      exact mem_pPlaces.mp hvp
    rw [← Finset.sum_fiberwise_of_maps_to (g := πE) (t := W_set) (fun v _ => hmap v)]
    have hfib : ∀ w ∈ W_set,
        ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => πE v = w),
          v.1.place.weight * Real.log (max ((πE v).abv (markP k 0)) ((πE v).abv (markP k 1))) =
        w.place.weight * Real.log (max (w.abv (markP k 0)) (w.abv (markP k 1))) := fun w hw => by
      obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
      have hw_mem : w.resPrime ∈ S_P := by
        rwa [show w.resPrime = p from Subtype.ext (mem_pPlaces.mp hwp)]
      have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥V_set => πE v = w),
          v.1.place.weight * Real.log (max ((πE v).abv (markP k 0)) ((πE v).abv (markP k 1))) =
          (∑ v : ↥V_set, if πE v = w then v.1.place.weight else 0) *
            Real.log (max (w.abv (markP k 0)) (w.abv (markP k 1))) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hv).2]
      rw [hterm, sum_weight_V_fiber_comap k M S_P hw_mem]
    rw [Finset.sum_congr rfl hfib, eq_comm]
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    simp only [Function.mem_support, ne_eq] at hw
    have hlog_ne : Real.log (max (w.abv (markP k 0)) (w.abv (markP k 1))) ≠ 0 :=
      fun h0 => hw (by rw [h0, mul_zero])
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w.resPrime, hmark_mem w hlog_ne, mem_pPlaces.mpr rfl⟩)
  have hmarkHeight_eq : mfr.markLogNormInt - ∑ v : ↥V_set, v.1.place.weight * repCorr_v v =
      markMass * hHex (markP k) := by
    rw [sub_eq_add_neg, hmarkLogNorm_eq, hmarkFin_eq, ← mul_add, hHex]
  -- Key identity 4: `W_Q_t = W_Q q.t`
  have hW_Q_eq : A_real_t + B_t * R_t - C_p0_t_sum = W_Q (fun u => (q.t u : ℝ)) := by
    rw [W_Q_eq_explicit_of_isStepProfile ht_stepC]
    dsimp only [A_real_t, B_t, R_t, C_p0_t_sum]
    rw [q.trace_eq]
    congr 1
    symm
    have htsum_eq : (∑' p : ℕ, if p.Prime then C_p0 p (fun u => (q.t u : ℝ)) else 0) =
        ∑ p ∈ S_P.image (fun p : Nat.Primes => (p : ℕ)),
          if p.Prime then C_p0 p (fun u => (q.t u : ℝ)) else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      split_ifs with hpp
      · by_contra hne
        exact hp (Finset.mem_image.mpr ⟨⟨p, hpp⟩, ht_mem ⟨p, hpp⟩ hne, rfl⟩)
      · rfl
    rw [htsum_eq, Finset.sum_image (f := fun p : ℕ => if p.Prime then C_p0 p (fun u => (q.t u : ℝ)) else 0)
      (g := fun p : Nat.Primes => (p : ℕ)) (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun p _ => by simp [p.property]
  -- Assemble `X : SymTransferInputs`
  let X : SymTransferInputs (2 * m₀) e ↥V_set pres.ιP pres.ιH :=
    { hn := h2m_pos
      he := he_pos
      n_v := fun v => v.1.place.weight
      G_v := G_v
      w_v := fun v => placeWeight k (πE v)
      h_alpha := fun v => hHex ((placeFlag k (πE v)).alphaK (E0 k))
      δ_v := δ_v
      D_v_sym := D_v_sym
      repCorr_v := repCorr_v
      C_p0_nt := C_p0_nt
      D_E := D_E F_data
      h_discr := h_discr
      Δ_sym := (2 * m₀ : ℝ) * R_t
      B_sym := (e : ℝ) * (symRank (2 * m₀) : ℝ) * (2 * m₀ : ℝ) * B_t
      G_sym_val := G_sym (2 * m₀)
      L_inf := mfr.L_inf
      qSqInt := qSqInt
      B_t := B_t
      R_t := R_t
      A_real_t := A_real_t
      C_p0_t_sum := C_p0_t_sum
      C_P_val := C_P_form q.core (fun i => (q.orders i : ℝ)) (fun _ => ())
      D_P_val := D_P_plus q.core (fun i => (q.orders i : ℝ))
      markLogNormInt := mfr.markLogNormInt
      markHeightInt := mfr.markLogNormInt - ∑ v : ↥V_set, v.1.place.weight * repCorr_v v
      R_pkt := fun j => R_slot F_data (pres.q_pkt j)
      B_pkt := fun j => B_slot F_data (pres.q_pkt j)
      R2_pkt := fun j => R2_slot F_data (pres.q_pkt j)
      A_Gamma_pkt := fun j => A_Gamma F_data (pres.q_pkt j)
      C_pkt := fun j => C_slot F_data (pres.q_pkt j)
      W_pkt := fun j => W_energy F_data (pres.q_pkt j)
      leafEnergySum := fun j =>
        ∑ l : Fin pres.D.numLeaves, W_energy F_data (pres.d_leaf j l) / pres.D.leafShare l
      D_mult_int := mfr.D_mult_int
      logLambda := Real.log pres.Λ
      R_sc := fun h => R_slot F_data (pres.q_sc h)
      B_sc := fun h => B_slot F_data (pres.q_sc h)
      R2_sc := fun h => R2_slot F_data (pres.q_sc h)
      A_Gamma_sc := fun h => A_Gamma F_data (pres.q_sc h)
      C_sc := fun h => C_slot F_data (pres.q_sc h)
      h_D_v_sym := fun v => by dsimp only [D_v_sym]; rw [mul_div_cancel_left₀ _ he_ne]
      h_C_p0_nt_sum := h_C_p0_nt_sum
      h_ΔB_sym := by push_cast; ring
      h_L_inf := mfr.hL_inf_id
      h_markHeight := rfl
      h_multiset_sq := sum_R2_slot_pkt_eq pres
      h_W_pkt := fun j => W_energy_eq_explicit F_data (pres.hpkt_step j) }
  -- Assemble `frame : X.FiniteFrame (EM k M) (Fin (2 * m₀ + 1) ⊕ pres.ιH) (↥V_set × Fin (2 * m₀ + 1))`
  let frame : X.FiniteFrame (EM k M) (Fin (2 * m₀ + 1) ⊕ pres.ιH) (↥V_set × Fin (2 * m₀ + 1)) :=
    { rows := mfr.M
      G := fun _ => symTotalColMetric (2 * m₀) pres.ιH hexMat
      positive := fun _ => symTotalColMetric_posDef (2 * m₀) pres.ιH hexMat_det
      conjugate := fun _ i j => (symTotalColMetric_conj (2 * m₀) pres.ιH hexMat i j).symm
      admissible := fun σ y => by
        change framePacketSq σ (fun _ => Real.exp (-Real.log pres.Λ)) mfr.M y ≤ _
        rw [hΛ_eq]
        exact mfr.h_admissible σ y
      block := orderedBlockQuotient (EM k M) (2 * m₀) mfr.blockEquiv
      ranks := fun h => by
        cases h with
        | none => simp [orderedBlockQuotient, prependBlockRows, symBlockQuotient, SymTransferInputs.rank, symRank]
        | some h₀ => simp [orderedBlockQuotient, prependBlockRows, scalarBlockQuotient, SymTransferInputs.rank]
      metrics := fun h => by
        cases h with
        | none =>
          dsimp only [orderedBlockQuotient]
          rw [prependBlockRows_logVolume_symTotal hexMat_det]
          exact symBlockQuotient_logVolume (EM k M) (2 * m₀) pres.ιH hexMat_det
        | some h₀ =>
          dsimp only [orderedBlockQuotient]
          rw [prependBlockRows_logVolume_symTotal hexMat_det]
          exact scalarBlockQuotient_logVolume (EM k M) (2 * m₀) h₀ hexMat_det
      flag := fun p => orderedSymFlagQuotient (EM k M) (2 * m₀) mfr.blockEquiv
        (flagMatEM k M p.1.1) (flagMatEM_det k M p.1.1) p.2
      weight := fun p => X.n_v p.1 * X.w_v p.1 * ((p.2.val : ℝ) - (m₀ : ℝ))
      balanced := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun v _ => ?_
        simp only [orderedSymFlagQuotient, prependBlockRows, symFlagQuotient, Nat.cast_one, mul_one,
          ← Finset.mul_sum]
        have hzero : ∑ k_idx : Fin (2 * m₀ + 1), ((k_idx.val : ℝ) - (m₀ : ℝ)) = 0 := by
          have h := sum_centered_eq_zero (2 * m₀)
          have hdiv : ∀ k_idx : Fin (2 * m₀ + 1),
              ((k_idx.val : ℝ) - (m₀ : ℝ)) = (1 / 2 : ℝ) * (2 * (k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ)) := by
            intro k_idx; push_cast; ring
          simp_rw [hdiv, ← Finset.mul_sum, h, mul_zero]
        rw [hzero, mul_zero]
      flags := by
        rw [Fintype.sum_prod_type]
        unfold SymTransferInputs.flags
        refine Finset.sum_congr rfl fun v _ => ?_
        have hinner : ∑ k_idx : Fin (2 * m₀ + 1),
            X.n_v v * X.w_v v * ((k_idx.val : ℝ) - (m₀ : ℝ)) *
              (orderedSymFlagQuotient (EM k M) (2 * m₀) mfr.blockEquiv
                (flagMatEM k M v.1) (flagMatEM_det k M v.1) k_idx).logVolume
                (fun _ => symTotalColMetric (2 * m₀) pres.ιH hexMat) =
            X.n_v v * X.w_v v *
              ∑ k_idx : Fin (2 * m₀ + 1), ((k_idx.val : ℝ) - (m₀ : ℝ)) *
                symGSLogLen (2 * m₀) (X.h_alpha v) k_idx := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k_idx _ => ?_
          dsimp only [orderedSymFlagQuotient]
          rw [prependBlockRows_logVolume_symTotal hexMat_det,
            symFlagQuotient_logVolume (EM k M) (2 * m₀) pres.ιH
              (flagMatEM k M v.1) (flagMatEM_det k M v.1) k_idx hexMat_det,
            flagMatEM_logNorm_eq_hHex k M v.1]
          change _ = X.n_v v * X.w_v v * (((k_idx.val : ℝ) - (m₀ : ℝ)) * _)
          ring
        rw [hinner]
        have hgs_sum : ∑ k_idx : Fin (2 * m₀ + 1), ((k_idx.val : ℝ) - (m₀ : ℝ)) *
            symGSLogLen (2 * m₀) (X.h_alpha v) k_idx =
            (dynkinIndex (2 * m₀) : ℝ) * X.h_alpha v := by
          unfold symGSLogLen
          have hrew : ∀ k_idx : Fin (2 * m₀ + 1),
              ((k_idx.val : ℝ) - (m₀ : ℝ)) *
                ((2 * (k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ)) * X.h_alpha v -
                  (1 / 2) * Real.log ((2 * m₀).choose k_idx.val)) =
              2 * (((k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ) / 2) ^ 2) * X.h_alpha v -
                (1 / 2) * (((k_idx.val : ℝ) - ((2 * m₀ : ℕ) : ℝ) / 2) *
                  Real.log ((2 * m₀).choose k_idx.val)) := by
            intro k_idx; push_cast; ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_half_centered_mul_log_choose (2 * m₀), mul_zero, sub_zero]
          have hdyn := two_mul_sum_sq_half_centered_eq_dynkin (2 * m₀)
          rw [hdyn]
        rw [hgs_sum]; ring
      totalMass := sum_R_slot_pkt_eq pres }
  have hrealizes : ∀ h : frame.CalibratedGraphs, pres.Realizes (frame.transfer_of_calibrated_graphs h) :=
    fun h =>
      { discr := rfl
        radius := fun _ => rfl
        pktArch := fun _ => rfl
        pktEnergy := fun _ => rfl
        leaves := fun _ => rfl
        scRadius := fun _ => rfl
        scLog := fun _ => rfl
        scSq := fun _ => rfl
        scArch := fun _ => rfl
        scContact := fun _ => rfl
        archTrace := rfl
        marks := c.exact_cost
        frame := rfl
        det := mfr.hD_mult_le }
  exact ⟨{
    q := q
    M := M
    hM_prime := hM_prime
    hM_odd := hM_odd
    hM_unram := hM_unram
    hM_large := hM_large
    c := c
    m := m₀
    J := J
    K := K
    hm := hm₀
    hJ := hJ
    hK := hK
    pres := pres
    hΛ := hΛ_eq
    hcost := hcost
    P_cls := P_cls
    hP_cls_eq := hP_cls_eq
    mfr := mfr
    S_P := S_P
    h2_mem := h2_mem
    h3_mem := h3_mem
    hMval_mem := hMval_mem
    hdiscr_mem := hdiscr_mem
    ht_mem := ht_mem
    hmark_mem := hmark_mem
    V_set := V_set
    hV_set := rfl
    X := X
    frame := frame
    hframe_rows := rfl
    hframe_G := rfl
    hframe_block := fun _ => rfl
    hframe_flag := fun _ => rfl
    hframe_weight := fun _ => rfl
    hX_n_v := fun _ => rfl
    hX_G_v := fun _ => rfl
    hX_w_v := fun _ => rfl
    hX_h_alpha := fun _ => rfl
    hX_δ_v := fun _ => rfl
    hX_repCorr := fun _ => rfl
    hX_C_p0_nt := fun _ => rfl
    hX_D_E := rfl
    hX_Δ_sym := rfl
    hX_B_sym := rfl
    hX_G_sym := rfl
    hX_L_inf := rfl
    hX_D_mult := rfl
    hX_logLambda := rfl
    hX_R_pkt := fun _ => rfl
    hX_B_pkt := fun _ => rfl
    hX_C_pkt := fun _ => rfl
    hX_leaf := fun _ => rfl
    hX_R_sc := fun _ => rfl
    hX_B_sc := fun _ => rfl
    hX_C_sc := fun _ => rfl
    hX_qSqInt := by
      change (e : ℝ) * qSqInt = ∑ k_idx : Fin (2 * m₀ + 1),
        R2_slot F_data (symTargetProfile F_data q.core q.trace q.orders m₀ k_idx)
      dsimp only [qSqInt]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k_idx _ => ?_
      unfold R2_slot
      have hconst : ∀ g : F_data.G,
          symTargetProfile F_data q.core q.trace q.orders m₀ k_idx g =
            symTargetProfile F_data q.core q.trace q.orders m₀ k_idx 1 := fun _ => rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    hX_markHeight := hmarkHeight_eq
    hX_W_Q := hW_Q_eq
    hX_archCost := archCost_le_C_P_diag_add_D_P_max q
    hrealizes := hrealizes }⟩

/-- **Final Bridge 4a Reduction:** if `pf.frame.CalibratedGraphs` holds for the concrete
`PresentedFrame17 n k`, then the certified spectral height inequality `1880 T ≤ 1647 H + 100000`
holds unconditionally at `(n, k)`! -/
theorem PresentedFrame17.real_spectral_bound_of_calibrated {n k : ℕ}
    (hn : 6000 ≤ n) (h17 : 17 ^ n ∣ M_val k)
    (pf : PresentedFrame17 n k) (hcal : pf.frame.CalibratedGraphs) :
    1880 * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      1647 * Real.log (M_val k : ℝ) + 100000 := by
  let D := pf.frame.transfer_of_calibrated_graphs hcal
  have hreal : pf.pres.Realizes D := pf.hrealizes hcal
  have hW_lt : |D.W_Q_t| ≤ 1 := by
    have heq : D.W_Q_t = W_Q (fun u => (pf.q.t u : ℝ)) := pf.hX_W_Q
    rw [heq]; exact pf.q.small.le
  have herr_le : D.totalErr / ((Fintype.card pf.F_data.G : ℝ) * (dynkinIndex (2 * pf.m) : ℝ)) ≤ 1 :=
    pf.pres.normalized_error D hreal pf.hcost
  have htr := D.prop_E2transfer_of_small_errors hW_lt herr_le
  -- Sum of `C_p0 aProfile / 2` over `V_set` equals `(1/2) * (Cp0_a 2 2 + Cp0_a 3 2)`
  have hCp0_sum : ∑ v : ↥pf.V_set, D.n_v v * (C_p0 v.1.resPrime.val aProfile / 2) =
      (1 / 2 : ℝ) * (Cp0_a ⟨2, Nat.prime_two⟩ 2 + Cp0_a ⟨3, Nat.prime_three⟩ 2) := by
    have hmap : ∀ v : ↥pf.V_set, v.1.resPrime ∈ pf.S_P := fun v => by
      have hv2 : v.1 ∈ pf.S_P.biUnion (fun q : Nat.Primes => pPlaces (EM k pf.M) q.val) :=
        pf.hV_set ▸ v.2
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv2
      rwa [show v.1.resPrime = p from Subtype.ext (mem_pPlaces.mp hvp)]
    have hfib : ∑ v : ↥pf.V_set, D.n_v v * (C_p0 v.1.resPrime.val aProfile / 2) =
        ∑ p ∈ pf.S_P, C_p0 p.val aProfile / 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : ↥pf.V_set => v.1.resPrime)
        (t := pf.S_P) (fun v _ => hmap v)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hterm : ∑ v ∈ Finset.univ.filter (fun v : ↥pf.V_set => v.1.resPrime = p),
          D.n_v v * (C_p0 v.1.resPrime.val aProfile / 2) =
          (∑ v : ↥pf.V_set, if v.1.resPrime = p then v.1.place.weight else 0) *
            (C_p0 p.val aProfile / 2) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hnv : D.n_v v = v.1.place.weight := pf.hX_n_v v
        have hv_eq : v.1.resPrime = p := (Finset.mem_filter.mp hv).2
        rw [hnv, hv_eq]
      have hsum1 : ∑ v : ↥pf.V_set, (if v.1.resPrime = p then v.1.place.weight else 0) = 1 := by
        rw [Finset.sum_coe_sort pf.V_set (fun v => if v.resPrime = p then v.place.weight else 0),
          pf.hV_set, ← Finset.sum_coe_sort]
        exact sum_weight_V_fiber_prime k pf.M pf.S_P hp
      rw [hterm, hsum1, one_mul]
    rw [hfib]
    let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    have hp23_ne : p2 ≠ p3 := fun h => by
      have := congrArg Subtype.val h; norm_num [p2, p3] at this
    have h23 : ({p2, p3} : Finset Nat.Primes) ⊆ pf.S_P := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact pf.h2_mem
      · exact pf.h3_mem
    rw [← Finset.sum_subset h23 (fun p _ hp23 => by
      have hp5 : 5 ≤ p.val := by
        have hp2 := p.property.two_le
        have hne2 : p.val ≠ 2 := fun h => hp23 (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
        have hne3 : p.val ≠ 3 := fun h => hp23 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
        have hne4 : p.val ≠ 4 := fun h => by have := p.property; rw [h] at this; norm_num at this
        omega
      rw [C_p0_aProfile_eq_zero_of_ge_five hp5, zero_div])]
    rw [Finset.sum_pair hp23_ne, C_p0_aProfile_eq_Cp0_a p2, C_p0_aProfile_eq_Cp0_a p3]
    ring
  -- Pull back `∑ v, n_v * placeNet k (π v)` to `∑ᶠ w : FinPlace (E0 k), w.place.weight * placeNet k w`
  have hnet_eq : ∑ v : ↥pf.V_set, D.n_v v * placeNet k (v.1.comap (embE0ToEM k pf.M)) =
      ∑ᶠ w : FinPlace (E0 k), w.place.weight * placeNet k w := by
    symm
    refine sum_over_places (fun v : ↥pf.V_set => v.1.comap (embE0ToEM k pf.M))
      (fun w => w.place.weight) (placeNet k) D.n_v fun w hw => ?_
    have hw_mem : w.resPrime ∈ pf.S_P := by
      by_cases hp3 : 3 < w.resPrime.val
      · have hdvd : w.resPrime.val ∣ M_val k := by
          by_contra hndvd; exact hw (placeNet_eq_zero_of_unram hp3 hndvd)
        exact pf.hMval_mem w.resPrime hdvd
      · have hp2 := w.resPrime.property.two_le
        have h23 : w.resPrime.val = 2 ∨ w.resPrime.val = 3 := by omega
        rcases h23 with h2 | h3
        · exact (show w.resPrime = ⟨2, Nat.prime_two⟩ from Subtype.ext h2) ▸ pf.h2_mem
        · exact (show w.resPrime = ⟨3, Nat.prime_three⟩ from Subtype.ext h3) ▸ pf.h3_mem
    have hrew : ∑ v : ↥pf.V_set, (if v.1.comap (embE0ToEM k pf.M) = w then D.n_v v else 0) =
        ∑ v : ↥pf.V_set, (if v.1.comap (embE0ToEM k pf.M) = w then v.1.place.weight else 0) :=
      Finset.sum_congr rfl fun v _ => by
        have hnv : D.n_v v = v.1.place.weight := pf.hX_n_v v
        rw [hnv]
    rw [hrew, Finset.sum_coe_sort pf.V_set
      (fun v => if v.comap (embE0ToEM k pf.M) = w then v.place.weight else 0),
      pf.hV_set, ← Finset.sum_coe_sort]
    exact sum_weight_V_fiber_comap k pf.M pf.S_P hw_mem
  have hnet_split : ∑ v : ↥pf.V_set, D.n_v v * (D.G_v v - D.w_v v * D.h_alpha v) =
      (∑ᶠ w : FinPlace (E0 k), w.place.weight * placeNet k w) -
      (1 / 2 : ℝ) * (Cp0_a ⟨2, Nat.prime_two⟩ 2 + Cp0_a ⟨3, Nat.prime_three⟩ 2) := by
    rw [← hnet_eq, ← hCp0_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hG : D.G_v v = placeW k (v.1.comap (embE0ToEM k pf.M)) - C_p0 v.1.resPrime.val aProfile / 2 :=
      pf.hX_G_v v
    have hw : D.w_v v = placeWeight k (v.1.comap (embE0ToEM k pf.M)) := pf.hX_w_v v
    have hh : D.h_alpha v = hHex ((placeFlag k (v.1.comap (embE0ToEM k pf.M))).alphaK (E0 k)) :=
      pf.hX_h_alpha v
    rw [hG, hw, hh]
    unfold placeNet
    ring
  rw [hnet_split] at htr
  have hmh : D.markHeightInt = markMass * hHex (markP k) := pf.hX_markHeight
  have hcorr : D.C_P_val + D.D_P_val ≤ C_P_diag + D_P_max := pf.hX_archCost
  have hE_err : 2 * (C_P_diag + D_P_max) +
      2 * (Cp0_a ⟨2, Nat.prime_two⟩ 2 + Cp0_a ⟨3, Nat.prime_three⟩ 2) + 28 ≤ 60 := by
    linarith [two_mul_CP_add_DP_lt_18, two_mul_Cp0_sum_lt_ten (N := 2) le_rfl]
  refine real_spectral_bound_of_general_ineq (by omega : 1 ≤ n) h17 (G := placeW k)
    (hasFiniteSupport_placeNet k) (fun _ => le_rfl) (E_err := 60) le_rfl ?_
  change 4 * ∑ᶠ w : FinPlace (E0 k), w.place.weight * placeNet k w ≤
    4 * markMass * hHex (markP k) + 60
  linarith

end ConcreteFrame17

end TwoBand.A274721
