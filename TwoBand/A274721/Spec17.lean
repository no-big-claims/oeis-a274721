import TwoBand.Core.Main
import TwoBand.A274721.FieldSetup

/-!
# OEIS A274721 · Instantiation as a `TwoBand.Core.TwoBandSpec`

Packages the explicit number field `E0 k = ℚ(i, ζ₃, √M, U)`, the nested intervals
`I = [2/5, 9/5)` and `J = [4/5, 3/2)`, the hexagonal Hermitian metric `hexMat`, the mark
`markP k = (1 - U, ζ - ζ² U)`, and the local flag/weight/contact/derivative data from
`A274721/FieldSetup.lean` into a concrete `TwoBand.Core.TwoBandSpec` at every potential
prime-17 exception `(n, k)` with `6000 ≤ n`, `k < 5 ^ n`, and `17 ^ n ∣ k² + 1`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721

open scoped BigOperators Classical Real
open NumberField OAI.NumberTheory.Transcendence.Arith TwoBand.Core

/-- Convert a local `A274721.UnimodFlag` to `TwoBand.Core.UnimodFlag`. -/
def toCoreFlag (F : TwoBand.A274721.UnimodFlag) : TwoBand.Core.UnimodFlag :=
  ⟨F.α, F.β, F.det_eq⟩

/-- `E0 k = ℚ(i, ζ₃, √M, U)` packaged as a `TwoBand.Core.RationalBaseField`. -/
def rationalBaseFieldE0 (k : ℕ) : RationalBaseField where
  K₀Subfield := E0Subfield k
  finDim := inferInstance
  isGalois := inferInstance
  hRat := isRationalGroup_E0 k
  conjAut := conjAut k
  conjAut_invol := conjAut_invol k
  conjAut_ne_one := fun h => by
    have hi := congrArg (fun g : E0 k ≃ₐ[ℚ] E0 k => (g (i0 k) : ℂ)) h
    rw [conjAut_i0, AlgEquiv.one_apply] at hi
    have hI : -Complex.I = Complex.I := hi
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2
  coe_conjAut := fun _ => rfl

/-- The A274721 nested two-band intervals `I = [2/5, 9/5)` and `J = [4/5, 3/2)`. -/
def nestedBands17 : NestedTwoBand where
  a₁ := 2 / 5
  a₂ := 4 / 5
  b₂ := 3 / 2
  b₁ := 9 / 5
  ha₁ := by norm_num
  h12 := by norm_num
  h22 := by norm_num
  h21 := by norm_num

/-- Finite set of bad primes `{2, 3} ∪ {p ∣ k² + 1}` for A274721. -/
def badPrimes17 (k : ℕ) : Finset Nat.Primes :=
  let P : Finset ℕ := insert 2 (insert 3 (M_val k).primeFactors)
  (P.filter Nat.Prime).attach.image fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩

private lemma mem_badPrimes17_of_two (k : ℕ) : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ badPrimes17 k := by
  refine Finset.mem_image.mpr ⟨⟨2, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Nat.prime_two⟩⟩,
    Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma mem_badPrimes17_of_three (k : ℕ) : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ badPrimes17 k := by
  refine Finset.mem_image.mpr ⟨⟨3, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Nat.prime_three⟩⟩,
    Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma mem_badPrimes17_of_dvd (k : ℕ) {p : Nat.Primes} (hd : p.val ∣ M_val k) :
    p ∈ badPrimes17 k := by
  refine Finset.mem_image.mpr ⟨⟨p.val, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨p.property, hd, M_val_ne_zero k⟩)), p.property⟩⟩,
    Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma not_mem_badPrimes17_iff (k : ℕ) {p : Nat.Primes} (hp : p ∉ badPrimes17 k) :
    p.val ≠ 2 ∧ p.val ≠ 3 ∧ ¬ p.val ∣ M_val k := by
  refine ⟨fun h2 => hp ((show p = ⟨2, Nat.prime_two⟩ from Subtype.ext h2) ▸ mem_badPrimes17_of_two k),
    fun h3 => hp ((show p = ⟨3, Nat.prime_three⟩ from Subtype.ext h3) ▸ mem_badPrimes17_of_three k),
    fun hd => hp (mem_badPrimes17_of_dvd k hd)⟩

/-- Complete `TwoBand.Core.TwoBandSpec` instance for OEIS A274721 at any potential
prime-17 exception `(n, k)` with `6000 ≤ n`, `k < 5 ^ n`, `17 ^ n ∣ k² + 1`. -/
def spec17 {n k : ℕ} (hn : 6000 ≤ n) (hk5 : k < 5 ^ n) (h17 : 17 ^ n ∣ M_val k) :
    TwoBandSpec where
  base := rationalBaseFieldE0 k
  bands := nestedBands17
  L_mat := TwoBand.Core.hexMat
  hL_det := TwoBand.Core.hexMat_det
  markP := markP k
  hmarkP_ne := markP_ne_zero k
  placeFlag := fun v => toCoreFlag (placeFlag k v)
  placeWeight := placeWeight k
  placeC := placeC k
  placeD := placeD k
  badPrimes := badPrimes17 k
  hplaceWeight_nonneg := placeWeight_nonneg k
  hplaceC_nonneg := placeC_nonneg k
  hplaceSlope_pivot_ne := fun v => (placeSlope_integral_and_contact k v).1
  hplaceSlope_integral := fun v => (placeSlope_integral_and_contact k v).2.1
  hplaceSlope_contact := fun v => (placeSlope_integral_and_contact k v).2.2
  hplaceD_le_val_D := fun F v hv σ hσ => placeD_le_val_D F k v hv σ hσ
  hplaceWeight_outside := fun v hv => by
    obtain ⟨_, _, hndvd⟩ := not_mem_badPrimes17_iff k hv
    unfold placeWeight
    exact ite_eq_right fun h => hndvd h.2
  hplaceC_outside := fun v hv => by
    obtain ⟨_, _, hndvd⟩ := not_mem_badPrimes17_iff k hv
    unfold placeC
    exact ite_eq_right fun h => hndvd h.2
  hplaceD_outside := fun v hv => by
    obtain ⟨h2, h3, hndvd⟩ := not_mem_badPrimes17_iff k hv
    unfold placeD
    rw [ite_eq_right (fun h => hndvd h.2), ite_eq_right (fun h => h.elim h2 h3)]
  hplaceFlag_outside := fun v hv => by
    obtain ⟨_, _, hndvd⟩ := not_mem_badPrimes17_iff k hv
    unfold placeFlag
    rw [dite_eq_right (fun h => hndvd h.2)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  halfMassStable := fun z hz => by
    have hn1 : 1 ≤ n := by omega
    have hstab := half_mass_stability hn (one_le_k_of_dvd_17 hn1 h17) hk5 h17 z hz
    have htot := total_flag_mass_ge hn1 h17
    have hhalf : (7 / 32 : ℝ) * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
        (∑ᶠ v : FinPlace (E0 k), v.place.weight * placeWeight k v) / 2 := by
      linarith
    exact hstab.le.trans hhalf

/-- **Unconditional Real Spectral Height Bound at `p = 17` via `TwoBand.Core.Main`:**
instantiates `two_band_spectral_height_ineq_lim` on `spec17 hn hk h17` and evaluates the
`C_p⁰(a)` sum at `p ∈ {2, 3}` (with `N = 2`) to deduce `1880 T ≤ 1647 H + 100000`. -/
theorem realSpectralHeightBound17_of_core : RealSpectralHeightBound17 := by
  intro n k hn hk h17
  have hmain := two_band_spectral_height_ineq_lim (spec17 hn hk h17)
  -- Evaluate `∑' p, if p.Prime then C_p0 p aProfile else 0 = Cp0_a 2 2 + Cp0_a 3 2`.
  have htsum : (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBands17.aProfile else 0) =
      Cp0_a ⟨2, Nat.prime_two⟩ 2 + Cp0_a ⟨3, Nat.prime_three⟩ 2 := by
    have hfin : (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBands17.aProfile else 0) =
        ∑ p ∈ ({2, 3} : Finset ℕ), if p.Prime then TwoBand.Height.C_p0 p nestedBands17.aProfile else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      split_ifs with hpp
      · have hne2 : p ≠ 2 := fun h => hp (by simp [h])
        have hne3 : p ≠ 3 := fun h => hp (by simp [h])
        have hne4 : p ≠ 4 := fun h => by rw [h] at hpp; norm_num at hpp
        have hp2 := hpp.two_le
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
        exact nestedBands17.C_p0_aProfile_eq_zero_of_ratio_le (p := ⟨p, hpp⟩)
          (by dsimp [nestedBands17]; linarith)
      · rfl
    rw [hfin, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
    simp only [Nat.prime_two, Nat.prime_three, ↓reduceIte]
    have h2 : TwoBand.Height.C_p0 2 nestedBands17.aProfile = nestedBands17.Cp0_a ⟨2, Nat.prime_two⟩ 2 :=
      nestedBands17.C_p0_aProfile_eq_Cp0_a ⟨2, Nat.prime_two⟩ (by dsimp [nestedBands17]; norm_num)
        (by dsimp [nestedBands17]; norm_num)
    have h3 : TwoBand.Height.C_p0 3 nestedBands17.aProfile = nestedBands17.Cp0_a ⟨3, Nat.prime_three⟩ 2 :=
      nestedBands17.C_p0_aProfile_eq_Cp0_a ⟨3, Nat.prime_three⟩ (by dsimp [nestedBands17]; norm_num)
        (by dsimp [nestedBands17]; norm_num)
    rw [h2, h3]
    rfl
  dsimp only [spec17] at hmain
  rw [htsum] at hmain
  have hbound := real_spectral_bound_of_ineq (n := n) (k := k) (N := 2) (by omega) h17 le_rfl hmain
  simpa [M_val] using hbound

end TwoBand.A274721
