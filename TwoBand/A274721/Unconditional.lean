import TwoBand.A274721.Spec17

/-!
# M5 · Unconditional Proof of OEIS A274721 (`oeis_a274721_main`)

Closes the full two-band spectral-height proof of OEIS A274721 unconditionally in Lean 4.34.1
directly as an instantiation of the generic `TwoBand.Core.Main` engine (`TwoBandSpec`):
1. `realSpectralHeightBound17_unconditional`: proves `RealSpectralHeightBound17` by applying
   `TwoBand.Core.two_band_spectral_height_ineq_lim` to `spec17`.
2. `oeis_a274721_main`: proves
   `∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n`
   unconditionally (complete kernel-checked proof using only `[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721

/-- **Unconditional Real Spectral Height Bound at `p = 17`:**
for every `n ≥ 6000`, `k < 5 ^ n`, and `17 ^ n ∣ k ^ 2 + 1`,
`1880 * (ord₁₇(k² + 1) * log 17) ≤ 1647 * log(k² + 1) + 100000`. -/
theorem realSpectralHeightBound17_unconditional : RealSpectralHeightBound17 :=
  realSpectralHeightBound17_of_core

/-- **Unconditional Proof of OEIS A274721** (`OMA.S_oeis_a274721.main`):
for every `n > 1`, `A274721(n) = A034939(n)` or `A274721(n) = 5 ^ n - A034939(n)`. -/
theorem oeis_a274721_main :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n :=
  main_of_real_spectral_height_bound realSpectralHeightBound17_unconditional

end TwoBand.A274721
