import TwoBand.A274721.Profile17
import TwoBand.Volume.GraphConstruction

/-!
# A274721 from a finite arithmetic realization

This file is a reduction. The unproved input is an explicit hypothesis
`HasRealizations17`. The cost estimate for profiles without a realization is
`Partition17.low_cost`. A volume comparison and matching arithmetic data are
still needed for at least one such profile at each potential exception.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721
open TwoBand.Height NumberField OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

/-- Sufficient input at a single integer. The packet cost is measured before
any transfer, with its trace, degree and local data fixed in the realization. -/
def HasRealizationAt (k : ℕ) : Prop :=
  ∃ (q : Partition17) (F : CyclotomicFieldData) (c : q.Classes F)
    (m J K : ℕ) (pres : q.Packet c m J K),
    pres.cost ≤ (order17Log k / 500 - 21) *
      ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)) ∧
    Partition17.Realized k pres

/-- Stability is already available in the base field. This formulation exposes
it to a prospective construction of the arithmetic realization. -/
def HasRealizations17 : Prop :=
  ∀ n k : ℕ, 6000 ≤ n → k < 5^n → 17^n ∣ M_val k →
    (∀ z : Fin 2 → E0 k, z ≠ 0 →
      (∑ᶠ v : FinPlace (E0 k), if (placeFlag k v).cross z = 0 then v.place.weight *
        placeWeight k v else 0) + markMass <
      (∑ᶠ v : FinPlace (E0 k), v.place.weight * placeWeight k v) / 2) →
    HasRealizationAt k

theorem exclude_17_of_realizations (h : HasRealizations17) {n k : ℕ}
    (hn : 6000 ≤ n) (hk : k < 5^n) : ¬17^n ∣ k^2 + 1 := by
  intro hv
  obtain ⟨q,F,c,m,J,K,pres,hcost,hr⟩ := h n k hn hk hv (stable17 hn hk hv)
  exact (Partition17.error_obstruction hn hk hv pres hr).not_ge hcost

theorem spectral_bound_of_realizations (h : HasRealizations17) : RealSpectralHeightBound17 := by
  intro n k hn hk hv
  exact (exclude_17_of_realizations h hn hk hv).elim

/-- Conditional endpoint with the original OEIS quantifiers. -/
theorem main_of_realizations (h : HasRealizations17) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n :=
  main_of_real_spectral_height_bound (spectral_bound_of_realizations h)


/-- A constructor using two successive limits of calibrated graph trials.
The volume inequality is a consequence of the inputs here. -/
theorem realization_of_graphs {n k : ℕ} (hn : 6000 ≤ n) (hv : 17^n ∣ M_val k)
    {q : Partition17} {F : CyclotomicFieldData} {c : q.Classes F} {m J K : ℕ}
    (pres : q.Packet c m J K)
    (hc : pres.cost ≤ 3 * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)))
    {V : Type} [Fintype V] (X : SymTransferInputs (2*m) (Fintype.card F.G) V pres.ιP pres.ιH)
    (Y : X.GraphFamily) (π : V → FinPlace (E0 k))
    (hr : pres.Realizes (X.transfer Y)) (hm : Matches17 k q.t (X.transfer Y) π) :
    HasRealizationAt k :=
  ⟨q,F,c,m,J,K,pres,
    hc.trans (mul_le_mul_of_nonneg_right (budget_pos hn hv).le (by positivity)),
    V,inferInstance,X.transfer Y,π,hr,hm⟩


/-- Concrete finite-frame version. All limiting passages are internal.
The unsupplied estimates concern the integral graphs in CalibratedGraphs. -/
theorem realization_of_calibrated_frame {n k : ℕ} (hn : 6000 ≤ n) (hv : 17^n ∣ M_val k)
    {q : Partition17} {F : CyclotomicFieldData} {c : q.Classes F} {m J K : ℕ}
    (pres : q.Packet c m J K)
    (hc : pres.cost ≤ 3 * ((Fintype.card F.G : ℝ) * (dynkinIndex (2*m) : ℝ)))
    {V E ι L : Type} [Fintype V] [Field E] [NumberField E] [Fintype ι] [Fintype L]
    (X : SymTransferInputs (2*m) (Fintype.card F.G) V pres.ιP pres.ιH)
    (frame : X.FiniteFrame E ι L) (h : frame.CalibratedGraphs) (π : V → FinPlace (E0 k))
    (hr : pres.Realizes (frame.transfer_of_calibrated_graphs h))
    (hm : Matches17 k q.t (frame.transfer_of_calibrated_graphs h) π) :
    HasRealizationAt k := by
  let R := Classical.choice frame.nonempty_rounded
  exact realization_of_graphs hn hv pres hc X (R.graphFamily (R.calibrated_of_all h)) π hr hm


end TwoBand.A274721
