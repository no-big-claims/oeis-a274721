import TwoBand.A274721.FiniteBands
import TwoBand.Calibration.CalibratedPacket

/-!
Comparison on the actual mark field and its permitted cyclotomic
extensions. The same split place supplies the shaping residue field and
the extra output prime. The bound is uniform across a joint test on
any nonempty finite collection of packets sharing the program.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721
open Calibration.Period.Schedule Calibration.Period.Schedule.CorrectedRoute

theorem sized_bands_E0 (a : ℕ) : HasPacketComparison (E0 a) :=
  packet_comparison (raw_windows_of_rational _ (isRationalGroup_E0 a))

theorem sized_bands_cyclotomic (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (K₀ : IntermediateField ℚ K) [IsGalois ℚ K₀] (hK₀ : TwoBand.Volume.IsRationalGroup Gal(K₀/ℚ))
    {M : ℕ} (hM : M.Prime) (h_unram : ¬ (M : ℤ) ∣ NumberField.discr K₀)
    {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    (hjoin : K₀ ⊔ IntermediateField.adjoin ℚ ({ζ} : Set K) = ⊤) :
    HasPacketComparison K :=
  packet_comparison (raw_windows_of_cyclotomic_join K K₀ hK₀ hM h_unram hζ hjoin)

end TwoBand.A274721
