import TwoBand.A274721.FieldSetup
import TwoBand.Calibration.ExtraSupport
import TwoBand.Calibration.GrowingPlacement

/-!
The actual mark field and its cyclotomic enlargements meet the
finite and growing arithmetic placement requirements. The size estimates on the
successive packet alphabets are separate from this assertion.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721
open Calibration.Period.Schedule

theorem finite_bands_E0 (a : ℕ) : HasFinitePlacements (E0 a) :=
  finite_placements (raw_windows_of_rational _ (isRationalGroup_E0 a))

theorem finite_bands_cyclotomic (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (K₀ : IntermediateField ℚ K) [IsGalois ℚ K₀] (hK₀ : TwoBand.Volume.IsRationalGroup Gal(K₀/ℚ))
    {M : ℕ} (hM : M.Prime) (h_unram : ¬ (M : ℤ) ∣ NumberField.discr K₀)
    {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    (hjoin : K₀ ⊔ IntermediateField.adjoin ℚ ({ζ} : Set K) = ⊤) :
    HasFinitePlacements K :=
  finite_placements (raw_windows_of_cyclotomic_join K K₀ hK₀ hM h_unram hζ hjoin)

theorem growing_bands_E0 (a : ℕ) : HasGrowingPlacements (E0 a) :=
  growing_placements (raw_windows_of_rational _ (isRationalGroup_E0 a))

theorem growing_bands_cyclotomic (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (K₀ : IntermediateField ℚ K) [IsGalois ℚ K₀] (hK₀ : TwoBand.Volume.IsRationalGroup Gal(K₀/ℚ))
    {M : ℕ} (hM : M.Prime) (h_unram : ¬ (M : ℤ) ∣ NumberField.discr K₀)
    {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    (hjoin : K₀ ⊔ IntermediateField.adjoin ℚ ({ζ} : Set K) = ⊤) :
    HasGrowingPlacements K :=
  growing_placements (raw_windows_of_cyclotomic_join K K₀ hK₀ hM h_unram hζ hjoin)

end TwoBand.A274721
