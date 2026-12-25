import TwoBand.Calibration.TheoremC
import TwoBand.A274721.FieldSetup

/-!
# Theorem C Specialization for `E0 a_field` (`A274721`)

Moves the A274721-specific specialization `thm_C_E0` out of `TwoBand.Calibration.TheoremC`
so the generic `TwoBand.Calibration` layer has zero dependency on `TwoBand.A274721`.
Preserves the compatibility symbol `TwoBand.Calibration.TheoremC.thm_C_E0` as well as
`TwoBand.A274721.thm_C_E0`.
-/

noncomputable section
set_option autoImplicit false

open Filter NumberField
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.WindowPrice
open TwoBand.Calibration
open TwoBand.Calibration.TheoremC
open TwoBand.Volume

namespace TwoBand.A274721

/-- Unconditional specialization of **Theorem C** to the explicit rational-Galois base field
`TwoBand.A274721.E0 a_field`. -/
theorem thm_C_E0 (a_field : ℕ) [Profiles] [Bose] [Degree.SegreTheory]
    (P : WindowPrice.System (E0 a_field))
    (tree : GateTree) (k r : ℕ) [NeZero (k + r)]
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot (E0 a_field) tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (L_row : Fin k → Fin r → 𝓞 (E0 a_field))
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order)
    (S_P : Finset Nat.Primes) {h_star : ℝ} (hh_star : 0 < h_star) (a_max : ℕ)
    {slack ε_err : ℝ} (hslack : 0 < slack) (hε_err : 0 < ε_err) :
    ∀ᶠ l : ℕ in atTop,
      ∃ sys : CalibratedSystem (E0 a_field) P tree k r slots L_row S_P h_star slack a_max (l : ℝ),
        sys.err ≤ ε_err :=
  thm_C (E0 a_field)
    (chebotarev_of_rational (E0 a_field) (isRationalGroup_E0 a_field))
    P tree k r slots hdisj L_row hind S_P hh_star a_max hslack hε_err

end TwoBand.A274721

namespace TwoBand.Calibration.TheoremC

/-- Compatibility re-export of `TwoBand.A274721.thm_C_E0`. -/
theorem thm_C_E0 (a_field : ℕ) [Profiles] [Bose] [Degree.SegreTheory]
    (P : WindowPrice.System (TwoBand.A274721.E0 a_field))
    (tree : GateTree) (k r : ℕ) [NeZero (k + r)]
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot (TwoBand.A274721.E0 a_field) tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (L_row : Fin k → Fin r → 𝓞 (TwoBand.A274721.E0 a_field))
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order)
    (S_P : Finset Nat.Primes) {h_star : ℝ} (hh_star : 0 < h_star) (a_max : ℕ)
    {slack ε_err : ℝ} (hslack : 0 < slack) (hε_err : 0 < ε_err) :
    ∀ᶠ l : ℕ in atTop,
      ∃ sys : CalibratedSystem (TwoBand.A274721.E0 a_field) P tree k r slots L_row S_P h_star slack a_max (l : ℝ),
        sys.err ≤ ε_err :=
  TwoBand.A274721.thm_C_E0 a_field P tree k r slots hdisj L_row hind S_P hh_star a_max hslack hε_err

end TwoBand.Calibration.TheoremC
