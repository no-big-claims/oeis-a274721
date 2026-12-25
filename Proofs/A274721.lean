import OMAStatements.S_oeis_a274721
import TwoBand.A274721.Unconditional

/-!
# Unconditional Proof of OEIS A274721 (`OMA.S_oeis_a274721.main`)

Directly proves the exact unmodified Left to Solve statement `OMA.S_oeis_a274721.main`:
  `∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n`
using only `[propext, Classical.choice, Quot.sound]`, without referencing
`OMA.S_oeis_a274721.main`.
-/

set_option autoImplicit false

namespace OMA

theorem solution_oeis_a274721 :
    ∀ n : ℕ, 1 < n →
      OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n :=
  TwoBand.A274721.oeis_a274721_main

end OMA
